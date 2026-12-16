package kvasir

import (
	"bytes"
	"reflect"
	"strings"
	"sync"
	"unsafe"
)

// A queue's events are compared by their bytes (appendOf) on every step: canonical checks its order, eventsIn skips a
// duplicate, checkKey and pack find its runs. A queue may hold the same event hundreds of times (the bus drops no
// duplicate), so each step used to encode hundreds of events. queueBytes compares two neighbours without encoding
// them when their memory is the same (sameQueued), and encodes every other event once.

// encodeQueued is queued's encoder, looked up once (appendOf looks it up on each call).
var encodeQueued = sync.OnceValue(func() encodeFunc { return encoderOf(reflect.TypeFor[queued]()).enc })

// appendQueued is appendOf(b, e): the same bytes, the ones kept in e.enc if it has them.
func appendQueued(b []byte, e *queued) []byte {
	if e.enc != "" {
		return append(b, e.enc...)
	}
	return encodeQueued()(b, unsafe.Pointer(e))
}

// queuedKey is e's bytes as a string: e.enc, or encoded.
func queuedKey(e *queued) string {
	if e.enc != "" {
		return e.enc
	}
	return string(encodeQueued()(nil, unsafe.Pointer(e)))
}

// sameQueued reports that a and b hold the same memory: the same strings, the same failures, the same Data (its type
// and data words: the same value, or a pointer to the same one). Their bytes are then the same, the encoder being a
// function of the memory it reads; false says nothing (the same bytes may sit in other memory).
func sameQueued(a, b *queued) bool {
	return a.Fails == b.Fails && a.Held == b.Held && a.Msg.Copy == b.Msg.Copy && a.Msg.Type == b.Msg.Type && a.Msg.ID == b.Msg.ID &&
		*(*[2]unsafe.Pointer)(unsafe.Pointer(&a.Msg.Data)) == *(*[2]unsafe.Pointer)(unsafe.Pointer(&b.Msg.Data))
}

// queueBytes compares each event of a queue with the one before it, in order, by their bytes.
type queueBytes struct {
	last, buf []byte
	// known: last holds the bytes of the event before the one compared (of the last one encoded, the same bytes as
	// every event since: each was sameQueued as the one before it)
	known bool
}

// compare compares q[i]'s bytes with q[i-1]'s, as bytes.Compare(q[i]'s, q[i-1]'s); it is called for i = 1, 2, ... of
// one queue (i = 1 starts the next queue).
func (r *queueBytes) compare(q []queued, i int) int {
	if i == 1 {
		r.known = false
	}
	if sameQueued(&q[i], &q[i-1]) {
		return 0
	}
	if q[i].enc != "" && q[i-1].enc != "" { // both kept: no encoding
		r.known = false
		return strings.Compare(q[i].enc, q[i-1].enc)
	}
	if !r.known {
		r.last = appendQueued(r.last[:0], &q[i-1])
	}
	r.buf = appendQueued(r.buf[:0], &q[i])
	c := bytes.Compare(r.buf, r.last)
	r.last, r.buf, r.known = r.buf, r.last, true
	return c
}
