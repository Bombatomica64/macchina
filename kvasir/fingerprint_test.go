package kvasir

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"
)

// The encoder reads a value's memory where it is (fingerprint.go); refAppend is the same bytes read through
// reflect.Value, field by field, as the encoder was first written: on values of every kind the encoder knows, the two
// agree, byte for byte (an interface's dynamic type written as the encoder's id for it, in both).
func refAppend(b []byte, v reflect.Value) []byte {
	t := v.Type()
	if t == timeType {
		tm := v.Interface().(time.Time)
		b = binary.AppendVarint(b, tm.UnixNano())
		return appendString(b, tm.Location().String())
	}
	switch t.Kind() {
	case reflect.Bool:
		if v.Bool() {
			return append(b, 1)
		}
		return append(b, 0)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return binary.AppendVarint(b, v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return binary.AppendUvarint(b, v.Uint())
	case reflect.Float32, reflect.Float64:
		return binary.LittleEndian.AppendUint64(b, math.Float64bits(v.Float()))
	case reflect.String:
		return appendString(b, v.String())
	case reflect.Slice:
		if v.IsNil() {
			return append(b, 0)
		}
		b = append(b, 1)
		if t.Elem().Kind() == reflect.Uint8 {
			return appendString(b, string(v.Bytes()))
		}
		b = binary.AppendUvarint(b, uint64(v.Len()))
		for i := range v.Len() {
			b = refAppend(b, v.Index(i))
		}
		return b
	case reflect.Array:
		for i := range v.Len() {
			b = refAppend(b, v.Index(i))
		}
		return b
	case reflect.Map:
		if v.IsNil() {
			return append(b, 0)
		}
		b = append(b, 1)
		b = binary.AppendUvarint(b, uint64(v.Len()))
		keys := v.MapKeys()
		if t.Key().Kind() == reflect.String {
			slices.SortFunc(keys, func(x, y reflect.Value) int { return strings.Compare(x.String(), y.String()) })
		} else {
			slices.SortFunc(keys, func(x, y reflect.Value) int {
				return cmp.Compare(string(refAppend(nil, x)), string(refAppend(nil, y)))
			})
		}
		for _, k := range keys {
			b = refAppend(b, k)
			b = refAppend(b, v.MapIndex(k))
		}
		return b
	case reflect.Pointer:
		if v.IsNil() {
			return append(b, 0)
		}
		return refAppend(append(b, 1), v.Elem())
	case reflect.Interface:
		if v.IsNil() {
			return append(b, 0)
		}
		e := v.Elem()
		b = binary.AppendUvarint(b, uint64(encoderOf(e.Type()).id))
		return refAppend(b, e)
	case reflect.Struct:
		for i := range t.NumField() {
			sf := t.Field(i)
			if !sf.IsExported() || sf.Tag.Get("json") == "-" {
				continue
			}
			b = refAppend(b, v.Field(i))
		}
		return b
	case reflect.Func, reflect.Chan, reflect.UnsafePointer:
		return append(b, 0)
	}
	panic("no fingerprint for " + t.String())
}

type (
	fkinds struct {
		B    bool
		I8   int8
		I16  int16
		I32  int32
		I    int
		U8   uint8
		U16  uint16
		U32  uint32
		U    uint
		UP   uintptr
		F32  float32
		F64  float64
		S    string
		Bs   []byte
		Arr  [3]int16
		E    [0]int
		P    *int
		PP   **string
		M    map[int]string
		MK   map[fkey][]int
		MA   map[any]bool
		MI   map[string]any
		Err  error
		Fn   func()
		Ch   chan int
		hid  int
		Skip int `json:"-"`
		List *flist
		At   time.Time
		Any  any
	}
	fkey struct {
		A int
		B string
	}
	flist struct {
		V    int
		Next *flist
	}
	onePtr  struct{ P *int }
	oneArr  [1]*int
	myBytes []byte
	ferr    struct{ Why string }
)

func (e ferr) Error() string { return e.Why }

func TestTheEncoderReadsMemoryAsReflectReadsValues(t *testing.T) {
	n, s := 7, "x"
	ps := &s
	vals := []any{
		nil, true, 3, int8(-3), uint16(9), float32(1.5), "s", []byte(nil), []byte{}, []byte("ab"), myBytes("cd"),
		[2]string{"a", "b"}, &n, onePtr{&n}, onePtr{}, oneArr{&n}, map[string]int(nil), map[string]int{},
		map[string]int{"b": 2, "a": 1, "c": 3}, []any{nil, 1, "1", onePtr{&n}, &n, map[string]any{"k": []any{1.5}}},
		errors.New("e"), ferr{"why"}, time.Date(2026, 10, 21, 3, 0, 0, 5, time.UTC), struct{}{},
		fkinds{}, benchWorld(), benchWorld().World,
		fkinds{B: true, I8: -1, I16: -300, I32: 1 << 20, I: -1 << 40, U8: 200, U16: 60000, U32: 1 << 31, U: 1 << 50,
			UP: 12, F32: -2.25, F64: math.Inf(1), S: "ü", Bs: []byte{0, 1}, Arr: [3]int16{1, -1, 2}, P: &n, PP: &ps,
			M: map[int]string{3: "c", -1: "a", 10: "x"}, MK: map[fkey][]int{{1, "a"}: {1}, {0, "b"}: nil, {1, ""}: {}},
			MA: map[any]bool{1: true, "1": false, onePtr{}: true, fkey{2, "z"}: true}, MI: map[string]any{"e": ferr{"x"}, "n": nil},
			Err: ferr{"inside"}, Fn: func() {}, Ch: make(chan int), hid: 5, Skip: 9,
			List: &flist{1, &flist{2, nil}}, At: time.Unix(5, 0).In(time.FixedZone("X", 3600)), Any: &flist{V: 3}},
	}
	for seed := range uint64(40) { // the random stages' states too
		st := rstage(seed)
		vals = append(vals, st.Sys.Initial[0], SysState[rworld]{World: st.Sys.Initial[0],
			Queues: map[string][]queued{"m0": {{Msg: Msg{Type: "t1", ID: fmt.Sprint(seed), Data: seed}}}}})
	}
	for i, v := range vals {
		var want []byte
		if v == nil {
			want = []byte{0}
		} else {
			want = refAppend(nil, reflect.ValueOf(v))
		}
		if got := appendState(nil, v); !bytes.Equal(got, want) {
			t.Errorf("value %d (%T): the encoder %x, reflect %x", i, v, got, want)
		}
	}
	// without boxing: the same bytes
	w := benchWorld()
	if !bytes.Equal(appendOf(nil, &w), appendState(nil, w)) || !bytes.Equal(appendOf(nil, &w.World), appendState(nil, w.World)) {
		t.Errorf("appendOf and appendState disagree")
	}
	var a any = fkey{1, "a"}
	if !bytes.Equal(appendOf(nil, &a), appendState(nil, a)) {
		t.Errorf("appendOf of an interface and appendState disagree")
	}
}
