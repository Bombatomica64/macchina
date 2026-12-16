package kvasir

import (
	"bytes"
	"encoding"
	"encoding/binary"
	"encoding/json"
	"math"
	"reflect"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"
)

// A state's fingerprint is its bytes as stateEncoder writes them, hashed: what json.Marshal of the state would say, in
// a compact form, a few times faster (CheckWhole's states are fingerprinted millions of times). Never coarser than the
// JSON: the same exported fields (json:"-" left out, an unexported embedded struct's own taken in), nil apart from empty where JSON tells them apart, and an
// interface's dynamic type besides its value (which JSON can't tell apart), a type with its own JSON or text marshaler
// also as what the marshaler writes (its fields may be unexported, as a math/big.Int's), so two states taken for one are two whose
// JSON is one; it may be finer, which only explores a state twice. Nor finer where it would count one state twice: a
// slice or map field with omitempty, which JSON leaves out nil or empty, is written alike for both (as nil), as the
// reducers' len reads them (a slice cloned or re-sliced to empty is the state a nil one is: macchina#26). Elsewhere
// (no omitempty, an element, a map's value) JSON writes null apart from [] or {}, and so does the encoder.
//
// Each type's encoder is built once, from its reflect.Type: a struct's fields as their offsets, a slice's or an
// array's elements by their size, so encoding reads the value's memory where it is (no reflect.Value a field, no copy
// of a map's keys and values one by one, no value boxed in an interface to be read).

// encodeFunc appends the bytes of the value at p to b. It reads the value only while it runs.
type encodeFunc func(b []byte, p unsafe.Pointer) []byte

// encoder is a type's encoder, its id (what an interface's dynamic type is written as) and whether an interface
// holding one of its values holds the value itself (a pointer's shape) or a pointer to it.
type encoder struct {
	enc    encodeFunc
	id     uint32
	direct bool
	parts  *part // its parts, if it is made of them (parts.go)
}

var (
	encoders sync.Map // reflect.Type → *encoder
	nextType uint32   // the last id given, under buildMu
	timeType = reflect.TypeFor[time.Time]()
)

// appendState appends v's bytes to b.
func appendState(b []byte, v any) []byte {
	if v == nil {
		return append(b, 0)
	}
	e := encoderOf(reflect.TypeOf(v))
	word := (*[2]unsafe.Pointer)(unsafe.Pointer(&v))[1]
	if e.direct { // its own variable: a pointer to it escapes, and only here is one allocated
		w := word
		return e.enc(b, unsafe.Pointer(&w))
	}
	return e.enc(b, word)
}

// appendOf is appendState(b, *v), without boxing *v in an interface (a copy of it on the heap): the same bytes. v must
// not point into the caller's stack frame for that (encodeFunc is a dynamic call, so v escapes): a buffer kept on the
// heap that the caller copies its value into, as a worker's.
func appendOf[T any](b []byte, v *T) []byte {
	t := reflect.TypeFor[T]()
	if t.Kind() == reflect.Interface { // appendState encodes its dynamic value
		return appendState(b, any(*v))
	}
	return encoderOf(t).enc(b, unsafe.Pointer(v))
}

// encoderOf is t's encoder, built once: under buildMu, a recursive type's encoder calling itself through a
// placeholder that only the builder sees until the encoder is whole, then published.
func encoderOf(t reflect.Type) *encoder {
	if e, ok := encoders.Load(t); ok {
		return e.(*encoder)
	}
	buildMu.Lock()
	defer buildMu.Unlock()
	if e, ok := encoders.Load(t); ok {
		return e.(*encoder)
	}
	building := map[reflect.Type]*encodeFunc{}
	encoderBuilding(t, building)
	built := func(t reflect.Type) encodeFunc {
		if f, ok := building[t]; ok {
			return *f
		}
		e, _ := encoders.Load(t)
		return e.(*encoder).enc
	}
	for t, f := range building {
		nextType++
		encoders.Store(t, &encoder{enc: *f, id: nextType, direct: direct(t), parts: partsOf(t, built)})
	}
	e, _ := encoders.Load(t)
	return e.(*encoder)
}

var buildMu sync.Mutex

// typeCache is an interface encoder's dynamic types' encoders, each in the slot its type word chooses (the dynamic
// type's, or the itab's: one per dynamic type for an interface type), so the encoders' table (a sync.Map, 5% of an
// exploration's time when looked up for every interface of every state) is read only on a miss. A slot is set once,
// whole (an atomic pointer): a reader sees its entry, or none, and the cores share its line without writing it.
type typeCache [64]atomic.Pointer[typeEntry]

type typeEntry struct {
	word unsafe.Pointer
	e    *encoder
}

func (c *typeCache) get(word unsafe.Pointer) *encoder {
	if t := c[typeSlot(word)].Load(); t != nil && t.word == word {
		return t.e
	}
	return nil
}

// put keeps word's encoder in its slot, if nothing is there: two types of one slot taking it from each other would have
// every core write the line all of them read. The second type's encoder is looked up in the table each time.
func (c *typeCache) put(word unsafe.Pointer, e *encoder) {
	if p := &c[typeSlot(word)]; p.Load() == nil {
		p.Store(&typeEntry{word, e})
	}
}

func typeSlot(word unsafe.Pointer) uintptr {
	return uintptr(uint64(uintptr(word)) * 0x9e3779b97f4a7c15 >> 58)
}

func encoderBuilding(t reflect.Type, building map[reflect.Type]*encodeFunc) encodeFunc {
	if e, ok := encoders.Load(t); ok {
		return e.(*encoder).enc
	}
	if p, ok := building[t]; ok {
		return func(b []byte, v unsafe.Pointer) []byte { return (*p)(b, v) }
	}
	p := new(encodeFunc)
	building[t] = p
	*p = newEncoder(t, func(t reflect.Type) encodeFunc { return encoderBuilding(t, building) })
	return *p
}

// direct says an interface holding a value of t holds the value itself in its data word (a pointer, a map, a chan, a
// func, a struct or an array of one of them alone), not a pointer to it: a zero value boxed then has a nil data word,
// while a boxed copy of a value held by pointer is never at nil.
func direct(t reflect.Type) bool {
	z := reflect.New(t).Elem().Interface()
	return (*[2]unsafe.Pointer)(unsafe.Pointer(&z))[1] == nil
}

func appendString(b []byte, s string) []byte {
	b = binary.AppendUvarint(b, uint64(len(s)))
	return append(b, s...)
}

// sliceHeader is a slice's memory: reflect's own reading of it (a nil slice is one with no data).
type sliceHeader struct {
	data     unsafe.Pointer
	len, cap int
}

// newEncoder builds t's encoder, sub giving the encoders of the types it holds (an interface's dynamic type's comes
// from encoderOf when encoding: it is known only then). A type with its own JSON or text marshaler is written as its
// fields and, after them, as what the marshaler writes: its fields alone may be the same for different JSON (a
// math/big.Int, a netip.Addr, a decimal: their state is unexported), and taking such states for one would leave a
// reachable state unexplored.
func newEncoder(t reflect.Type, sub func(reflect.Type) encodeFunc) encodeFunc {
	if !marshals(t) {
		return fieldEncoder(t, sub)
	}
	fields := fieldEncoder(t, sub)
	return func(b []byte, p unsafe.Pointer) []byte {
		b = fields(b, p)
		// through a pointer, so a marshaler with a pointer receiver is called too (finer than json.Marshal of the
		// value, never coarser)
		j, err := json.Marshal(reflect.NewAt(t, p).Interface())
		if err != nil {
			return appendString(append(b, 1), err.Error())
		}
		return appendString(append(b, 0), string(j))
	}
}

var (
	jsonMarshalerType = reflect.TypeFor[json.Marshaler]()
	textMarshalerType = reflect.TypeFor[encoding.TextMarshaler]()
)

// marshals says t's values (or pointers to them) write their own JSON or text, so its fields don't say its JSON. A
// pointer and an interface say nothing of their own: the encoder of what they hold decides. time.Time is written exactly
// already. A scalar (a bool, a number, a string: macchina.Kind, an enum with MarshalText) is written whole by its own
// encoder, and a marshaler is a function of its value, so equal bytes are equal JSON without asking it: json.Marshal
// there only cost (29 ns -> 220 ns and 4 allocations for a state with two outputs, on every the reference system model).
func marshals(t reflect.Type) bool {
	if t == timeType || t.Kind() == reflect.Pointer || t.Kind() == reflect.Interface {
		return false
	}
	switch t.Kind() {
	case reflect.Bool, reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64, reflect.Uint, reflect.Uint8,
		reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr, reflect.Float32, reflect.Float64, reflect.String:
		return false
	}
	pt := reflect.PointerTo(t)
	return t.Implements(jsonMarshalerType) || t.Implements(textMarshalerType) ||
		pt.Implements(jsonMarshalerType) || pt.Implements(textMarshalerType)
}

// fieldEncoder is t's encoder from its fields, elements and kind alone.
func fieldEncoder(t reflect.Type, sub func(reflect.Type) encodeFunc) encodeFunc {
	if t == timeType {
		return func(b []byte, p unsafe.Pointer) []byte {
			tm := (*time.Time)(p)
			b = binary.AppendVarint(b, tm.UnixNano())
			return appendString(b, tm.Location().String())
		}
	}
	switch t.Kind() {
	case reflect.Bool:
		return func(b []byte, p unsafe.Pointer) []byte {
			if *(*bool)(p) {
				return append(b, 1)
			}
			return append(b, 0)
		}
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		switch t.Size() {
		case 1:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendVarint(b, int64(*(*int8)(p))) }
		case 2:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendVarint(b, int64(*(*int16)(p))) }
		case 4:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendVarint(b, int64(*(*int32)(p))) }
		}
		return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendVarint(b, *(*int64)(p)) }
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		switch t.Size() {
		case 1:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendUvarint(b, uint64(*(*uint8)(p))) }
		case 2:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendUvarint(b, uint64(*(*uint16)(p))) }
		case 4:
			return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendUvarint(b, uint64(*(*uint32)(p))) }
		}
		return func(b []byte, p unsafe.Pointer) []byte { return binary.AppendUvarint(b, *(*uint64)(p)) }
	case reflect.Float32:
		return func(b []byte, p unsafe.Pointer) []byte {
			return binary.LittleEndian.AppendUint64(b, math.Float64bits(float64(*(*float32)(p))))
		}
	case reflect.Float64:
		return func(b []byte, p unsafe.Pointer) []byte {
			return binary.LittleEndian.AppendUint64(b, math.Float64bits(*(*float64)(p)))
		}
	case reflect.String:
		return func(b []byte, p unsafe.Pointer) []byte { return appendString(b, *(*string)(p)) }
	case reflect.Slice:
		if t.Elem().Kind() == reflect.Uint8 { // []byte: JSON's base64, here its bytes
			return func(b []byte, p unsafe.Pointer) []byte {
				h := (*sliceHeader)(p)
				if h.data == nil {
					return append(b, 0)
				}
				b = append(b, 1)
				return appendString(b, unsafe.String((*byte)(h.data), h.len))
			}
		}
		elem, size := sub(t.Elem()), t.Elem().Size()
		return func(b []byte, p unsafe.Pointer) []byte {
			h := (*sliceHeader)(p)
			if h.data == nil {
				return append(b, 0)
			}
			b = append(b, 1)
			b = binary.AppendUvarint(b, uint64(h.len))
			for i := range h.len {
				b = elem(b, unsafe.Add(h.data, uintptr(i)*size))
			}
			return b
		}
	case reflect.Array:
		elem, size, n := sub(t.Elem()), t.Elem().Size(), t.Len()
		return func(b []byte, p unsafe.Pointer) []byte {
			for i := range n {
				b = elem(b, unsafe.Add(p, uintptr(i)*size))
			}
			return b
		}
	case reflect.Map:
		return mapEncoder(t, sub)
	case reflect.Pointer:
		elem := sub(t.Elem())
		return func(b []byte, p unsafe.Pointer) []byte {
			e := *(*unsafe.Pointer)(p)
			if e == nil {
				return append(b, 0)
			}
			return elem(append(b, 1), e)
		}
	case reflect.Interface:
		empty := t.NumMethod() == 0
		var seen typeCache // this interface's dynamic types' encoders, by their type word
		return func(b []byte, p unsafe.Pointer) []byte {
			words := (*[2]unsafe.Pointer)(p) // its type (or itab) and its data
			if words[0] == nil {
				return append(b, 0)
			}
			e := seen.get(words[0])
			if e == nil {
				var dt reflect.Type
				if empty {
					dt = reflect.TypeOf(*(*any)(p))
				} else {
					dt = reflect.NewAt(t, p).Elem().Elem().Type()
				}
				e = encoderOf(dt)
				seen.put(words[0], e)
			}
			b = binary.AppendUvarint(b, uint64(e.id))
			if e.direct {
				return e.enc(b, unsafe.Pointer(&words[1]))
			}
			return e.enc(b, words[1])
		}
	case reflect.Struct:
		type field struct {
			off uintptr
			enc encodeFunc
		}
		var fields []field
		for i := range t.NumField() {
			sf := t.Field(i)
			if !encoded(sf) {
				continue
			}
			enc := sub(sf.Type)
			if omitEmpty(sf.Tag) {
				enc = emptyAsNil(sf.Type, enc)
			}
			fields = append(fields, field{sf.Offset, enc})
		}
		return func(b []byte, p unsafe.Pointer) []byte {
			for _, f := range fields {
				b = f.enc(b, unsafe.Add(p, f.off))
			}
			return b
		}
	case reflect.Func, reflect.Chan, reflect.UnsafePointer:
		return func(b []byte, p unsafe.Pointer) []byte { return append(b, 0) } // JSON can't encode them either
	}
	panic("kvasir: no fingerprint for " + t.String())
}

// encoded says a struct's field is in its bytes: one JSON writes, exported and not json:"-", or embedded as a struct
// (or a pointer to one) whose type is unexported, whose exported fields JSON writes as the outer struct's
// (macchina#28).
func encoded(sf reflect.StructField) bool {
	if sf.Tag.Get("json") == "-" {
		return false
	}
	if sf.IsExported() {
		return true
	}
	t := sf.Type
	if t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	return sf.Anonymous && t.Kind() == reflect.Struct
}

// omitEmpty says a field's json tag has omitempty.
func omitEmpty(tag reflect.StructTag) bool {
	_, opts, _ := strings.Cut(tag.Get("json"), ",")
	for opts != "" {
		var o string
		o, opts, _ = strings.Cut(opts, ",")
		if o == "omitempty" {
			return true
		}
	}
	return false
}

// emptyAsNil is enc for a field with omitempty: a slice or a map of length zero written as a nil one (what JSON writes
// for both: nothing), anything else as enc writes it.
func emptyAsNil(t reflect.Type, enc encodeFunc) encodeFunc {
	switch t.Kind() {
	case reflect.Slice:
		return func(b []byte, p unsafe.Pointer) []byte {
			if (*sliceHeader)(p).len == 0 {
				return append(b, 0)
			}
			return enc(b, p)
		}
	case reflect.Map:
		return func(b []byte, p unsafe.Pointer) []byte {
			if *(*unsafe.Pointer)(p) == nil || reflect.NewAt(t, p).Elem().Len() == 0 {
				return append(b, 0)
			}
			return enc(b, p)
		}
	}
	return enc
}

// mapEncoder is a map's encoder: its entries in the order of their keys (a string key's own order, another key's
// bytes'), each key's bytes then its value's. The entries are copied once into two slices to be read in place, the
// slices reused from one map to the next (a pool: maps are encoded at once by every worker, and in one another).
func mapEncoder(t reflect.Type, sub func(reflect.Type) encodeFunc) encodeFunc {
	kt, vt := t.Key(), t.Elem()
	key, val := sub(kt), sub(vt)
	ks, vs := kt.Size(), vt.Size()
	kslice, vslice := reflect.SliceOf(kt), reflect.SliceOf(vt)
	stringKeys := kt.Kind() == reflect.String
	var pool sync.Pool // of *mapScratch
	return func(b []byte, p unsafe.Pointer) []byte {
		m := reflect.NewAt(t, p).Elem()
		if m.IsNil() {
			return append(b, 0)
		}
		b = append(b, 1)
		n := m.Len()
		b = binary.AppendUvarint(b, uint64(n))
		if n == 0 {
			return b
		}
		sc, _ := pool.Get().(*mapScratch)
		if sc == nil {
			sc = new(mapScratch)
		}
		if !sc.keys.IsValid() || sc.keys.Len() < n {
			sc.keys, sc.vals = reflect.MakeSlice(kslice, n, n), reflect.MakeSlice(vslice, n, n)
		}
		it := &sc.it
		it.Reset(m)
		for i := 0; i < n && it.Next(); i++ {
			sc.keys.Index(i).SetIterKey(it)
			sc.vals.Index(i).SetIterValue(it)
		}
		it.Reset(reflect.Value{})
		kp, vp := sc.keys.UnsafePointer(), sc.vals.UnsafePointer()
		order := sc.order[:0]
		for i := range n {
			order = append(order, i)
		}
		if stringKeys {
			slices.SortFunc(order, func(x, y int) int {
				return strings.Compare(*(*string)(unsafe.Add(kp, uintptr(x)*ks)), *(*string)(unsafe.Add(kp, uintptr(y)*ks)))
			})
		} else { // the keys' own bytes give the order
			kb, ends := sc.kb[:0], append(sc.ends[:0], 0)
			for i := range n {
				kb = key(kb, unsafe.Add(kp, uintptr(i)*ks))
				ends = append(ends, len(kb))
			}
			slices.SortFunc(order, func(x, y int) int {
				return bytes.Compare(kb[ends[x]:ends[x+1]], kb[ends[y]:ends[y+1]])
			})
			sc.kb, sc.ends = kb, ends
		}
		for _, i := range order {
			b = key(b, unsafe.Add(kp, uintptr(i)*ks))
			b = val(b, unsafe.Add(vp, uintptr(i)*vs))
		}
		sc.order = order
		pool.Put(sc)
		return b
	}
}

// mapScratch is what a map's encoder reuses: its entries' copies (a slice of its keys, one of its values: at least as
// long as the map, what is past it left from an earlier one), their order, the keys' bytes.
type mapScratch struct {
	keys, vals reflect.Value
	it         reflect.MapIter
	order      []int
	kb         []byte
	ends       []int
}
