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
			if !encoded(sf) {
				continue
			}
			f := v.Field(i)
			if (f.Kind() == reflect.Slice || f.Kind() == reflect.Map) && f.Len() == 0 &&
				slices.Contains(strings.Split(sf.Tag.Get("json"), ",")[1:], "omitempty") {
				b = append(b, 0) // as nil: JSON leaves both out
				continue
			}
			b = refAppend(b, f)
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
		OS   []string       `json:"os,omitempty"`
		OM   map[string]int `json:",omitempty"`
		OB   []byte         `json:"ob,string,omitempty"`
		OP   *[]int         `json:"op,omitempty"`
	}
	fkey struct {
		A int
		B string
	}
	flist struct {
		V    int
		Next *flist
	}
	fin struct {
		N   int
		hid int
		S   []string `json:",omitempty"`
	}
	fhidden int
	fembeds struct {
		fin
		*flist
		fhidden
		Out int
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
		fkinds{}, benchWorld(), benchWorld().World, fembeds{}, fembeds{fin{1, 2, []string{}}, &flist{V: 3}, 4, 5},
		fkinds{OS: []string{}, OM: map[string]int{}, OB: []byte{}, OP: &[]int{}, M: map[int]string{}, Bs: []byte{}},
		fkinds{OS: []string{"a"}, OM: map[string]int{"a": 1}, OB: []byte{1}, OP: new([]int)},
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

// The encoder tells nil from empty exactly where JSON does (macchina#26): not in a slice or map field with
// omitempty, which JSON leaves out either way and the reducers' len reads alike; elsewhere (no omitempty, an element,
// a map's value, behind a pointer) JSON writes null apart from [] and {}, and the encoder writes them apart too.
func TestTheEncoderTellsNilFromEmptyWhereJSONDoes(t *testing.T) {
	type (
		omitS struct {
			S []string `json:"s,omitempty"`
		}
		omitM struct {
			M map[string]int `json:",omitempty"`
		}
		omitB struct {
			B []byte `json:"b,omitempty"`
		}
		omitP struct {
			P *[]string `json:"p,omitempty"`
		}
		keptS struct{ S []string }
		keptM struct{ M map[string]int }
		keptB struct{ B []byte }
		inRun struct {
			R Run[omitS] `json:"r"`
		}
	)
	empty := []string{"IT"}[1:]
	pairs := [][2]any{
		{omitS{}, omitS{S: empty}}, {omitS{}, omitS{S: slices.Clone(empty)}}, {omitM{}, omitM{M: map[string]int{}}},
		{omitB{}, omitB{B: []byte{}}}, {omitS{}, omitS{S: []string{""}}}, {omitM{}, omitM{M: map[string]int{"": 0}}},
		{omitP{P: new([]string)}, omitP{P: &empty}}, {omitP{}, omitP{P: new([]string)}},
		{keptS{}, keptS{S: empty}}, {keptM{}, keptM{M: map[string]int{}}}, {keptB{}, keptB{B: []byte{}}},
		{[][]string{nil}, [][]string{{}}}, {map[string][]string{"k": nil}, map[string][]string{"k": {}}},
		{[]omitS{{}}, []omitS{{S: empty}}}, {map[string]omitS{"k": {}}, map[string]omitS{"k": {S: empty}}},
		{inRun{}, inRun{R: Run[omitS]{S: omitS{S: empty}, Queue: []Out{}, Published: []string{}, Fails: empty}}},
		{SysState[omitS]{}, SysState[omitS]{Queues: map[string][]queued{}, Running: map[string]*running{}}},
	}
	for i, p := range pairs {
		a, b := mustJSON(p[0]), mustJSON(p[1])
		sameJSON := bytes.Equal(a, b)
		if same := bytes.Equal(appendState(nil, p[0]), appendState(nil, p[1])); same != sameJSON {
			t.Errorf("pair %d (%T): JSON %s and %s, the encoder same %v", i, p[0], a, b, same)
		}
	}
}

// An embedded struct whose type is unexported is in the bytes as in JSON, which writes its exported fields as the
// outer struct's (macchina#28): two states apart only there are two, not one; its unexported fields and an embedded
// value of an unexported non-struct type, which JSON leaves out, are left out.
func TestTheEncoderReadsAnUnexportedEmbeddedStructAsJSONDoes(t *testing.T) {
	type (
		inner  struct{ N int }
		byVal  struct{ inner }
		byPtr  struct{ *inner }
		tagged struct {
			inner `json:"in"`
		}
		skipped struct {
			inner `json:"-"`
		}
		deeper struct{ byVal }
	)
	pairs := [][2]any{
		{byVal{inner{1}}, byVal{inner{2}}}, {byPtr{&inner{1}}, byPtr{&inner{2}}}, {byPtr{}, byPtr{&inner{}}},
		{tagged{inner{1}}, tagged{inner{2}}}, {skipped{inner{1}}, skipped{inner{2}}}, {deeper{}, deeper{byVal{inner{1}}}},
		{fembeds{}, fembeds{fin: fin{N: 1}}}, {fembeds{}, fembeds{fin: fin{hid: 1}}}, {fembeds{}, fembeds{fhidden: 1}},
		{fembeds{}, fembeds{fin: fin{S: []string{}}}}, {fembeds{}, fembeds{flist: &flist{}}},
	}
	for i, p := range pairs {
		a, b := mustJSON(p[0]), mustJSON(p[1])
		sameJSON := bytes.Equal(a, b)
		if same := bytes.Equal(appendState(nil, p[0]), appendState(nil, p[1])); same != sameJSON {
			t.Errorf("pair %d (%T): JSON %s and %s, the encoder same %v", i, p[0], a, b, same)
		}
	}
}
