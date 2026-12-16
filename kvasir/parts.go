package kvasir

import (
	"encoding/binary"
	"reflect"
	"slices"
	"unsafe"
)

// A step changes little of a state: a field or two of the world, its run, a queue. The state it leaves is encoded
// taking the bytes of what it didn't change from the state it came from (deltaEncoder), not by writing every field
// again: encoding was a quarter of an exploration's CPU on the reference system's stages.
//
// The same bytes: an encoder is a function of the memory it reads (as sameQueued counts on), so a part of a value whose
// own memory is the same word for word, its pointers too, has the same bytes, as long as what the pointers lead to has
// not been written meanwhile. Nothing writes it in a model whose loads and effects are pure, which the explorer asks
// for already (a state's every step starts from the same value). It is checked, not only asked: once a state's steps are
// taken it is encoded again, whole, and other bytes than before stop the exploration there (deltaEncoder.unchanged).

// part is a piece of a type's memory: a field, an element of an array, or a struct or an array of them (kids). Its
// leaves are numbered in the order their bytes are written.
type part struct {
	off, size   uintptr
	enc         encodeFunc // a leaf's
	always      bool       // a leaf as quick to encode as to compare
	kids        []part
	first, last int
}

// partsOf are t's parts, if it is a struct or an array written as them one after the other; sub gives the encoders.
func partsOf(t reflect.Type, sub func(reflect.Type) encodeFunc) *part {
	if !composite(t) {
		return nil
	}
	n := 0
	p := partOf(t, 0, sub(t), sub, &n)
	return &p
}

// composite says t's bytes are its fields' or its elements', and nothing else.
func composite(t reflect.Type) bool {
	if t == timeType || marshals(t) {
		return false
	}
	return t.Kind() == reflect.Struct || t.Kind() == reflect.Array && t.Len() <= 16 && composite(t.Elem())
}

func partOf(t reflect.Type, off uintptr, enc encodeFunc, sub func(reflect.Type) encodeFunc, n *int) part {
	p := part{off: off, size: t.Size(), first: *n}
	switch {
	case !composite(t):
		p.enc = enc
		switch t.Kind() {
		case reflect.Slice, reflect.Map, reflect.Pointer, reflect.Interface, reflect.Array, reflect.Struct:
		default:
			p.always = true
		}
		*n++
	case t.Kind() == reflect.Array:
		for i := range t.Len() {
			p.kids = append(p.kids, partOf(t.Elem(), off+uintptr(i)*t.Elem().Size(), sub(t.Elem()), sub, n))
		}
	default:
		for i := range t.NumField() {
			sf := t.Field(i)
			if !encoded(sf) {
				continue
			}
			enc := sub(sf.Type)
			if omitEmpty(sf.Tag) {
				enc = emptyAsNil(sf.Type, enc)
			}
			p.kids = append(p.kids, partOf(sf.Type, off+sf.Offset, enc, sub, n))
		}
	}
	p.last = *n
	return p
}

// whole appends the bytes of the value at v, and to ends where each leaf's end in b.
func (p *part) whole(b []byte, v unsafe.Pointer, ends []int) ([]byte, []int) {
	if p.enc != nil {
		b = p.enc(b, unsafe.Add(v, p.off))
		return b, append(ends, len(b))
	}
	for i := range p.kids {
		b, ends = p.kids[i].whole(b, v, ends)
	}
	return b, ends
}

// delta appends the bytes of the value at v, those of the parts whose memory is the one at from taken from its: old,
// with ends where each leaf starts in it, and the last ends (one more than the leaves).
func (p *part) delta(b []byte, v, from unsafe.Pointer, old []byte, ends []int) []byte {
	if p.always {
		return p.enc(b, unsafe.Add(v, p.off))
	}
	if sameMemory(unsafe.Add(v, p.off), unsafe.Add(from, p.off), p.size) {
		return append(b, old[ends[p.first]:ends[p.last]]...)
	}
	if p.enc != nil {
		return p.enc(b, unsafe.Add(v, p.off))
	}
	for i := range p.kids {
		b = p.kids[i].delta(b, v, from, old, ends)
	}
	return b
}

func sameMemory(a, b unsafe.Pointer, n uintptr) bool {
	return unsafe.String((*byte)(a), n) == unsafe.String((*byte)(b), n)
}

// deltaEncoder writes the states one state's steps lead to, as sysEncoder does, the same bytes: one worker's.
type deltaEncoder[W any] struct {
	e     *sysEncoder[W]
	from  *SysState[W] // nil: none, each state encoded whole
	old   []byte       // its bytes
	ends  []int        // where the world's leaves start in them, and the world's end, then the same for each run's
	world int          // the world's bytes
	runs  []runBytes
	keys  []string
	again []byte
}

// runBytes is where a run's bytes are in deltaEncoder.old.
type runBytes struct {
	r          *running
	start, end int
	ends       int // where its leaves' starts are in deltaEncoder.ends (its state has parts)
	parts      *part
}

// begin takes s as the state the next ones come from; s is not to change until the next begin.
func (d *deltaEncoder[W]) begin(s *SysState[W]) {
	d.from = s
	b, ends := d.old[:0], append(d.ends[:0], 0)
	if p := d.e.parts; p != nil {
		b, ends = p.whole(b, unsafe.Pointer(&s.World), ends)
	} else {
		b = d.e.world(b, unsafe.Pointer(&s.World))
		ends = append(ends, len(b))
	}
	d.world = len(b)
	b = d.e.appendQueues(b, s, &d.keys)
	d.runs = d.runs[:0]
	if len(s.Running) == 0 {
		b = append(b, 0)
	} else {
		b = append(b, 1)
		b = binary.AppendUvarint(b, uint64(len(s.Running)))
		for _, k := range stringKeys(s.Running, &d.keys) {
			r := s.Running[k]
			b = appendString(b, k)
			x := runBytes{r: r, start: len(b)}
			if r == nil {
				b = append(b, 0)
			} else {
				b = append(b, 1)
				b = appendQueued(b, &r.Msg)
				enc, data := d.e.runEncoder(&r.Run)
				if enc == nil {
					b = append(b, 0)
				} else {
					b = binary.AppendUvarint(b, uint64(enc.id))
					if enc.parts != nil && !enc.direct {
						x.parts, x.ends = enc.parts, len(ends)
						b, ends = enc.parts.whole(b, data, append(ends, len(b)))
					} else {
						b = enc.enc(b, data)
					}
				}
			}
			x.end = len(b)
			d.runs = append(d.runs, x)
		}
	}
	d.old, d.ends = appendCounts(b, s), ends
}

// appendWorld appends w's bytes to b.
func (d *deltaEncoder[W]) appendWorld(b []byte, w *W) []byte {
	if p := d.e.parts; p != nil && d.from != nil {
		return p.delta(b, unsafe.Pointer(w), unsafe.Pointer(&d.from.World), d.old, d.ends)
	}
	return d.e.world(b, unsafe.Pointer(w))
}

// append appends s's bytes to b.
func (d *deltaEncoder[W]) append(b []byte, s *SysState[W]) []byte {
	if d.from == nil {
		return d.e.append(b, s, &d.keys)
	}
	b = d.appendWorld(b, &s.World)
	b = d.e.appendQueues(b, s, &d.keys)
	if len(s.Running) == 0 {
		b = append(b, 0)
	} else {
		b = append(b, 1)
		b = binary.AppendUvarint(b, uint64(len(s.Running)))
		for _, k := range stringKeys(s.Running, &d.keys) {
			b = appendString(b, k)
			b = d.appendRunning(b, s.Running[k], d.from.Running[k])
		}
	}
	return appendCounts(b, s)
}

// appendRunning appends r's bytes, old the same member's run in the state before (nil: none).
func (d *deltaEncoder[W]) appendRunning(b []byte, r, old *running) []byte {
	if r == nil {
		return append(b, 0)
	}
	var x *runBytes
	if old != nil {
		x = &d.runs[slices.IndexFunc(d.runs, func(x runBytes) bool { return x.r == old })]
	}
	if r == old {
		return append(b, d.old[x.start:x.end]...)
	}
	b = append(b, 1)
	b = appendQueued(b, &r.Msg)
	enc, data := d.e.runEncoder(&r.Run)
	if enc == nil {
		return append(b, 0)
	}
	b = binary.AppendUvarint(b, uint64(enc.id))
	if x != nil && x.parts != nil && x.parts == enc.parts { // the same type
		_, was := d.e.runEncoder(&old.Run)
		return enc.parts.delta(b, data, was, d.old, d.ends[x.ends:])
	}
	return enc.enc(b, data)
}

// unchanged says the state the last ones came from still has the bytes it had at begin.
func (d *deltaEncoder[W]) unchanged() bool {
	d.again = d.e.append(d.again[:0], d.from, &d.keys)
	return string(d.again) == string(d.old)
}
