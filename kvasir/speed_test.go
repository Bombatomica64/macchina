package kvasir

import (
	"bytes"
	"reflect"
	"testing"
	"unsafe"
)

// What the exploration's shortcuts keep: a step never writes the state it starts from (clone shares its queues and
// runs: the state before must keep its bytes), an event's bytes kept where it is made (queued.enc) are its bytes, and
// the state's own encoder (sysEncoder) writes the reflected encoder's bytes.
// On the random systems, every state reached (breadth first, a few thousand at most) is stepped by each of its events,
// its bytes compared before and after, and every queued event's kept bytes compared with its encoding.
func TestAStepLeavesTheStateBeforeAndKeepsTheEventsBytes(t *testing.T) {
	t.Parallel()
	enc := encoderOf(reflect.TypeFor[SysState[rworld]]()).enc
	bytesOf := func(s SysState[rworld]) []byte {
		box := new(SysState[rworld])
		*box = s
		return enc(nil, unsafe.Pointer(box))
	}
	kept := func(seed uint64, s SysState[rworld]) {
		for name, q := range s.Queues {
			for i := range q {
				if q[i].enc == "" {
					continue
				}
				e := q[i]
				e.enc = ""
				if want := string(encodeQueued()(nil, unsafe.Pointer(&e))); q[i].enc != want {
					t.Fatalf("seed %d: %s's event %d keeps bytes not its own", seed, name, i)
				}
			}
		}
	}
	sysEnc := newSysEncoder[rworld]()
	stepped, withBytes := 0, 0
	for seed := range seeds {
		sys := rsystem(seed)
		var todo []SysState[rworld]
		seen := map[string]bool{}
		for _, w := range sys.Initial {
			todo = append(todo, SysState[rworld]{World: w})
		}
		for len(todo) > 0 && len(seen) < 3000 {
			s := todo[0]
			todo = todo[1:]
			before := bytesOf(s)
			if seen[string(before)] {
				continue
			}
			seen[string(before)] = true
			kept(seed, s)
			var keys []string
			box := new(SysState[rworld])
			*box = s
			if got := sysEnc.append(nil, box, &keys); !bytes.Equal(got, before) {
				t.Fatalf("seed %d: the state's encoder writes other bytes than the reflected one:\n%x\n%x", seed, got, before)
			}
			evs, env, err := safeEvents(sys, s)
			if err != nil {
				continue
			}
			for _, e := range evs {
				s2, err := safeMove(sys, s, e, env)
				if err != nil {
					continue
				}
				stepped++
				if after := bytesOf(s); !bytes.Equal(before, after) {
					t.Fatalf("seed %d: the step %s wrote the state it started from", seed, e.EventName())
				}
				for _, q := range s2.Queues {
					for i := range q {
						if q[i].enc != "" {
							withBytes++
						}
					}
				}
				todo = append(todo, s2)
			}
		}
	}
	t.Logf("%d steps, %d queued events with their bytes kept", stepped, withBytes)
	if stepped == 0 || withBytes == 0 {
		t.Fatal("nothing stepped, or no event keeps its bytes")
	}
}
