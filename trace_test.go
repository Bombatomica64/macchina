package macchina_test

import (
	"bytes"
	"errors"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
)

func recordRetry(t *testing.T, evs ...string) []byte {
	t.Helper()
	var buf bytes.Buffer
	rec := macchina.NewRecorder[fetch, string, out](retry(maxAttempts, false), &buf)
	s := fetch{Phase: "idle", Left: eventBudget}
	at := time.Date(2026, 10, 13, 12, 0, 0, 0, time.UTC)
	for i, e := range evs {
		var err error
		if s, _, err = rec.Step(at.Add(time.Duration(i)*time.Second), s, e); err != nil {
			t.Fatal(err)
		}
	}
	return buf.Bytes()
}

func TestReplayMatches(t *testing.T) {
	recs, err := macchina.ReadTrace(bytes.NewReader(recordRetry(t, "start", "err", "timer", "ok")))
	if err != nil {
		t.Fatal(err)
	}
	var diagram macchina.DiagramBuilder
	final, err := macchina.Replay(retry(maxAttempts, false), fetch{Phase: "idle", Left: eventBudget}, recs, macchina.ReplayOptions[fetch, string]{
		Observe: func(a fetch, e string, b fetch) { diagram.Observe(a.Phase, e, b.Phase) },
	})
	if err != nil {
		t.Fatal(err)
	}
	if final.Phase != "done" || final.Attempt != 2 {
		t.Fatalf("final state %+v", final)
	}
	if n := len(diagram.Diagram().Transitions); n != 4 {
		t.Fatalf("observed %d transitions, want 4", n)
	}
}

func TestReplayReportsFirstDivergence(t *testing.T) {
	recs, err := macchina.ReadTrace(bytes.NewReader(recordRetry(t, "start", "err", "timer", "err", "timer", "ok")))
	if err != nil {
		t.Fatal(err)
	}
	// The code now allows only two attempts: the second "err" gives up.
	_, err = macchina.Replay(retry(2, false), fetch{Phase: "idle", Left: eventBudget}, recs, macchina.ReplayOptions[fetch, string]{})
	var d *macchina.Divergence
	if !errors.As(err, &d) {
		t.Fatalf("want a divergence, got %v", err)
	}
	if d.Index != 3 || d.Field != "outputs" || !d.At.Equal(time.Date(2026, 10, 13, 12, 0, 3, 0, time.UTC)) {
		t.Fatalf("divergence %+v", d)
	}
	t.Log(d)
}

func TestReplayDetectsWrongStartingState(t *testing.T) {
	recs, _ := macchina.ReadTrace(bytes.NewReader(recordRetry(t, "start")))
	_, err := macchina.Replay(retry(maxAttempts, false), fetch{Phase: "idle", Left: 99}, recs, macchina.ReplayOptions[fetch, string]{})
	var d *macchina.Divergence
	if !errors.As(err, &d) || d.Field != "state_before_hash" {
		t.Fatalf("want a state hash divergence, got %v", err)
	}
}

func TestTraceLineFormat(t *testing.T) {
	line := bytes.TrimSpace(recordRetry(t, "start"))
	want := `{"at":"2026-10-13T12:00:00Z","event":"start","state_before_hash":"` + macchina.Hash(fetch{Phase: "idle", Left: eventBudget}) +
		`","outputs":[{"kind":"command","name":"Fetch","payload":1}],"state_after":{"phase":"requesting","attempt":1,"left":7}}`
	if string(line) != want {
		t.Fatalf("got  %s\nwant %s", line, want)
	}
}
