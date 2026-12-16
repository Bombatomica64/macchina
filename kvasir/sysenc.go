package kvasir

import (
	"encoding/binary"
	"reflect"
	"slices"
	"unsafe"
)

// sysEncoder writes a SysState's bytes as its reflected encoder does (encoderOf), the same bytes, without it for the
// state's own part: its queues and runs, two maps the reflected encoder reads through reflect's map iterator, and
// their events, which a queued event keeps already (queued.enc). The world is written by its own reflected encoder.
// On the reference system's writer's stage the maps' encoding was 15% of an exploration's CPU.
type sysEncoder[W any] struct {
	world encodeFunc
	parts *part     // the world's parts (parts.go)
	runs  typeCache // the runs' dynamic types' encoders
}

func newSysEncoder[W any]() *sysEncoder[W] {
	e := encoderOf(reflect.TypeFor[W]())
	return &sysEncoder[W]{world: e.enc, parts: e.parts}
}

// append appends s's bytes to b. scratch is the caller's, for the maps' keys.
func (e *sysEncoder[W]) append(b []byte, s *SysState[W], keys *[]string) []byte {
	b = e.world(b, unsafe.Pointer(&s.World))
	b = e.appendQueues(b, s, keys)
	// Running, omitempty
	if len(s.Running) == 0 {
		b = append(b, 0)
	} else {
		b = append(b, 1)
		b = binary.AppendUvarint(b, uint64(len(s.Running)))
		for _, k := range stringKeys(s.Running, keys) {
			r := s.Running[k]
			b = appendString(b, k)
			if r == nil {
				b = append(b, 0)
				continue
			}
			b = append(b, 1)
			b = appendQueued(b, &r.Msg)
			b = e.appendRun(b, &r.Run)
		}
	}
	return appendCounts(b, s)
}

// appendCounts writes what a state has after its runs: its counts, and what was published. One function for every
// encoder of a state (sysEncoder, deltaEncoder): a field left out of one of them is two states taken for one.
func appendCounts[W any](b []byte, s *SysState[W]) []byte {
	b = binary.AppendVarint(b, int64(s.Crashes))
	b = binary.AppendVarint(b, int64(s.Faults))
	b = binary.AppendVarint(b, int64(s.Lost))
	if len(s.Sent) == 0 { // omitempty
		return append(b, 0)
	}
	b = append(b, 1)
	b = binary.AppendUvarint(b, uint64(len(s.Sent)))
	for _, k := range s.Sent {
		b = appendString(b, k)
	}
	return b
}

// appendQueues writes s's queues, omitempty: nil or empty written as nil.
func (e *sysEncoder[W]) appendQueues(b []byte, s *SysState[W], keys *[]string) []byte {
	if len(s.Queues) == 0 {
		return append(b, 0)
	}
	b = append(b, 1)
	b = binary.AppendUvarint(b, uint64(len(s.Queues)))
	for _, k := range stringKeys(s.Queues, keys) {
		q := s.Queues[k]
		b = appendString(b, k)
		if q == nil {
			b = append(b, 0)
			continue
		}
		b = append(b, 1)
		b = binary.AppendUvarint(b, uint64(len(q)))
		for i := range q {
			b = appendQueued(b, &q[i])
		}
	}
	return b
}

// appendRun writes a run (an any) as the reflected encoder writes an interface: its dynamic type's id, then its value.
func (e *sysEncoder[W]) appendRun(b []byte, p *any) []byte {
	enc, data := e.runEncoder(p)
	if enc == nil {
		return append(b, 0)
	}
	b = binary.AppendUvarint(b, uint64(enc.id))
	return enc.enc(b, data)
}

// runEncoder is the encoder of *p's dynamic type (nil: *p is nil) and where its value is.
func (e *sysEncoder[W]) runEncoder(p *any) (*encoder, unsafe.Pointer) {
	words := (*[2]unsafe.Pointer)(unsafe.Pointer(p))
	if words[0] == nil {
		return nil, nil
	}
	enc := e.runs.get(words[0])
	if enc == nil {
		enc = encoderOf(reflect.TypeOf(*p))
		e.runs.put(words[0], enc)
	}
	if enc.direct {
		return enc, unsafe.Pointer(&words[1])
	}
	return enc, words[1]
}

// stringKeys are m's keys in order, in *keys (reused).
func stringKeys[V any](m map[string]V, keys *[]string) []string {
	ks := (*keys)[:0]
	for k := range m {
		ks = append(ks, k)
	}
	slices.Sort(ks)
	*keys = ks
	return ks
}
