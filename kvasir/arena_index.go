package kvasir

import (
	"bytes"
	"hash/maphash"
)

// stateIndex finds a state among an arena's by its bytes (appendOf, what CheckWhole fingerprints): a hash of them
// picks the candidates, and each is compared byte for byte with the state kept (unpacked and encoded again), so two
// states are one exactly when their bytes are, whatever the hash. It keeps 12 bytes or so a state, not its bytes (a
// key string a state was its whole encoding, queues and all).
type stateIndex[W any] struct {
	seed  maphash.Seed
	first map[uint64]int32   // a hash's first state
	more  map[uint64][]int32 // the other states with that hash (a collision of 64 bits: rare)
	h     uint64             // the hash of the state last looked up, for insert
	buf   []byte             // its bytes
	other []byte             // a candidate's
	box   *SysState[W]       // a state's place on the heap, to read its bytes without boxing it (appendOf)
}

// arenaHashMask is ANDed into every hash: a test narrows it, so that states collide, to see they are still told
// apart by their bytes.
var arenaHashMask = ^uint64(0)

func newStateIndex[W any]() *stateIndex[W] {
	return &stateIndex[W]{seed: maphash.MakeSeed(), first: map[uint64]int32{}, more: map[uint64][]int32{},
		box: new(SysState[W])}
}

// lookup is the index of the state of states with s's bytes, if there is one.
func (x *stateIndex[W]) lookup(s SysState[W], states []packedState[W]) (int, bool) {
	x.buf = x.bytesOf(x.buf, s)
	x.h = maphash.Bytes(x.seed, x.buf) & arenaHashMask
	i, ok := x.first[x.h]
	if !ok {
		return 0, false
	}
	if x.same(i, states) {
		return int(i), true
	}
	for _, j := range x.more[x.h] {
		if x.same(j, states) {
			return int(j), true
		}
	}
	return 0, false
}

// insert records state i as the one lookup last missed.
func (x *stateIndex[W]) insert(i int) {
	if _, ok := x.first[x.h]; ok {
		x.more[x.h] = append(x.more[x.h], int32(i))
		return
	}
	x.first[x.h] = int32(i)
}

// same reports that states[i] has the bytes last looked up.
func (x *stateIndex[W]) same(i int32, states []packedState[W]) bool {
	x.other = x.bytesOf(x.other, states[i].unpack())
	return bytes.Equal(x.buf, x.other)
}

func (x *stateIndex[W]) bytesOf(b []byte, s SysState[W]) []byte {
	*x.box = s
	b = appendOf(b[:0], x.box)
	*x.box = SysState[W]{}
	return b
}
