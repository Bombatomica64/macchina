package kvasir

import (
	"cmp"
	"encoding/binary"
	"math"
	"reflect"
	"slices"
	"strings"
	"sync"
	"time"
)

// A state's fingerprint is its bytes as stateEncoder writes them, hashed: what json.Marshal of the state would say, in
// a compact form, a few times faster (CheckWhole's states are fingerprinted millions of times). Never coarser than the
// JSON: the same exported fields (json:"-" left out), nil apart from empty where JSON tells them apart, and an
// interface's dynamic type besides its value (which JSON can't tell apart), so two states taken for one are two whose
// JSON is one; it may be finer, which only explores a state twice.

// encodeFunc appends v's bytes to b.
type encodeFunc func(b []byte, v reflect.Value) []byte

var (
	encoders sync.Map // reflect.Type → encodeFunc
	typeIDs  sync.Map // reflect.Type → uint32: an interface's dynamic type
	nextType struct {
		sync.Mutex
		n uint32
	}
	timeType = reflect.TypeFor[time.Time]()
)

// appendState appends v's bytes to b.
func appendState(b []byte, v any) []byte {
	if v == nil {
		return append(b, 0)
	}
	rv := reflect.ValueOf(v)
	return encoderOf(rv.Type())(b, rv)
}

// encoderOf is t's encoder, built once: under buildMu, a recursive type's encoder calling itself through a
// placeholder that only the builder sees until the encoder is whole, then published.
func encoderOf(t reflect.Type) encodeFunc {
	if f, ok := encoders.Load(t); ok {
		return f.(encodeFunc)
	}
	buildMu.Lock()
	defer buildMu.Unlock()
	building := map[reflect.Type]*encodeFunc{}
	f := encoderBuilding(t, building)
	for t, f := range building {
		encoders.Store(t, *f)
	}
	return f
}

var buildMu sync.Mutex

func encoderBuilding(t reflect.Type, building map[reflect.Type]*encodeFunc) encodeFunc {
	if f, ok := encoders.Load(t); ok {
		return f.(encodeFunc)
	}
	if p, ok := building[t]; ok {
		return func(b []byte, v reflect.Value) []byte { return (*p)(b, v) }
	}
	p := new(encodeFunc)
	building[t] = p
	*p = newEncoder(t, func(t reflect.Type) encodeFunc { return encoderBuilding(t, building) })
	return *p
}

func typeID(t reflect.Type) uint32 {
	if id, ok := typeIDs.Load(t); ok {
		return id.(uint32)
	}
	nextType.Lock()
	defer nextType.Unlock()
	if id, ok := typeIDs.Load(t); ok {
		return id.(uint32)
	}
	nextType.n++
	typeIDs.Store(t, nextType.n)
	return nextType.n
}

func appendString(b []byte, s string) []byte {
	b = binary.AppendUvarint(b, uint64(len(s)))
	return append(b, s...)
}

// newEncoder builds t's encoder, sub giving the encoders of the types it holds (an interface's dynamic type's comes
// from encoderOf when encoding: it is known only then).
func newEncoder(t reflect.Type, sub func(reflect.Type) encodeFunc) encodeFunc {
	if t == timeType {
		return func(b []byte, v reflect.Value) []byte {
			tm := v.Interface().(time.Time)
			b = binary.AppendVarint(b, tm.UnixNano())
			return appendString(b, tm.Location().String())
		}
	}
	switch t.Kind() {
	case reflect.Bool:
		return func(b []byte, v reflect.Value) []byte {
			if v.Bool() {
				return append(b, 1)
			}
			return append(b, 0)
		}
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return func(b []byte, v reflect.Value) []byte { return binary.AppendVarint(b, v.Int()) }
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return func(b []byte, v reflect.Value) []byte { return binary.AppendUvarint(b, v.Uint()) }
	case reflect.Float32, reflect.Float64:
		return func(b []byte, v reflect.Value) []byte {
			return binary.LittleEndian.AppendUint64(b, math.Float64bits(v.Float()))
		}
	case reflect.String:
		return func(b []byte, v reflect.Value) []byte { return appendString(b, v.String()) }
	case reflect.Slice:
		if t.Elem().Kind() == reflect.Uint8 { // []byte: JSON's base64, here its bytes
			return func(b []byte, v reflect.Value) []byte {
				if v.IsNil() {
					return append(b, 0)
				}
				b = append(b, 1)
				return appendString(b, string(v.Bytes()))
			}
		}
		elem := sub(t.Elem())
		return func(b []byte, v reflect.Value) []byte {
			if v.IsNil() {
				return append(b, 0)
			}
			b = append(b, 1)
			b = binary.AppendUvarint(b, uint64(v.Len()))
			for i := range v.Len() {
				b = elem(b, v.Index(i))
			}
			return b
		}
	case reflect.Array:
		elem := sub(t.Elem())
		return func(b []byte, v reflect.Value) []byte {
			for i := range v.Len() {
				b = elem(b, v.Index(i))
			}
			return b
		}
	case reflect.Map:
		key, val := sub(t.Key()), sub(t.Elem())
		stringKeys := t.Key().Kind() == reflect.String
		return func(b []byte, v reflect.Value) []byte {
			if v.IsNil() {
				return append(b, 0)
			}
			b = append(b, 1)
			b = binary.AppendUvarint(b, uint64(v.Len()))
			keys := v.MapKeys()
			if stringKeys {
				slices.SortFunc(keys, func(x, y reflect.Value) int { return strings.Compare(x.String(), y.String()) })
			} else { // the keys' own bytes give the order
				slices.SortFunc(keys, func(x, y reflect.Value) int {
					return cmp.Compare(string(key(nil, x)), string(key(nil, y)))
				})
			}
			for _, k := range keys {
				b = key(b, k)
				b = val(b, v.MapIndex(k))
			}
			return b
		}
	case reflect.Pointer:
		elem := sub(t.Elem())
		return func(b []byte, v reflect.Value) []byte {
			if v.IsNil() {
				return append(b, 0)
			}
			return elem(append(b, 1), v.Elem())
		}
	case reflect.Interface:
		return func(b []byte, v reflect.Value) []byte {
			if v.IsNil() {
				return append(b, 0)
			}
			e := v.Elem()
			b = binary.AppendUvarint(b, uint64(typeID(e.Type())))
			return encoderOf(e.Type())(b, e)
		}
	case reflect.Struct:
		type field struct {
			index int
			enc   encodeFunc
		}
		var fields []field
		for i := range t.NumField() {
			sf := t.Field(i)
			if !sf.IsExported() || sf.Tag.Get("json") == "-" {
				continue
			}
			fields = append(fields, field{i, sub(sf.Type)})
		}
		return func(b []byte, v reflect.Value) []byte {
			for _, f := range fields {
				b = f.enc(b, v.Field(f.index))
			}
			return b
		}
	case reflect.Func, reflect.Chan, reflect.UnsafePointer:
		return func(b []byte, v reflect.Value) []byte { return append(b, 0) } // JSON can't encode them either
	}
	panic("kvasir: no fingerprint for " + t.String())
}
