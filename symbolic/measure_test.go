package symbolic

import (
	"fmt"
	"os"
	"syscall"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/lp"
)

// cpu is the process's CPU time (user + system): wall clock is unusable on a shared, loaded machine.
func cpu() time.Duration {
	var ru syscall.Rusage
	_ = syscall.Getrusage(syscall.RUSAGE_SELF, &ru)
	return time.Duration(ru.Utime.Nano() + ru.Stime.Nano())
}

func measure(f func()) time.Duration { s := cpu(); f(); return cpu() - s }

// TestMeasureAgainstExhaustive prints the comparison of docs/symbolic.md: exhaustive exploration of growing
// instances against the symbolic proofs for all of them. Opt-in: SYMBOLIC_MEASURE=1.
func TestMeasureAgainstExhaustive(t *testing.T) {
	if os.Getenv("SYMBOLIC_MEASURE") == "" {
		t.Skip("SYMBOLIC_MEASURE=1 to run")
	}
	out := func(format string, a ...any) { fmt.Printf(format+"\n", a...) }

	m := retryModel(false)
	out("## retry with budget (A attempts, L events)")
	out("| instance | states | edges | CPU | result |")
	out("|---|---|---|---|---|")
	for _, in := range [][2]int64{{3, 8}, {3, 64}, {8, 256}, {16, 1024}, {32, 4096}} {
		spec, _ := m.Spec(map[string]int64{"A": in[0], "L": in[1]})
		var rep *macchina.Report[State, Event, Out]
		d := measure(func() {
			rep = macchina.Explore(spec, macchina.Options{Budget: int(in[1]), Walks: -1, MaxStates: 1 << 22})
		})
		out("| A=%d L=%d | %d | %d | %s | ok=%v complete=%v |", in[0], in[1], rep.States, rep.Edges, d.Round(time.Millisecond), rep.Err() == nil, rep.Complete)
	}
	var r1, r2, r3 *Report
	d := measure(func() {
		r1, _ = Check(m, Options{})
		r2, _ = Terminates(m, nil, Options{})
		r3, _ = Within(m, m.Terminal, V("L"), Options{})
	})
	out("| every A ≥ 1, L ≥ 1 (symbolic: properties, determinism, termination, ≤ L events) | – | – | %s | %d LPs, %s/%s/%s |",
		d.Round(time.Millisecond), r1.LPs+r2.LPs+r3.LPs, r1.Verdicts[0].Status, r2.Verdicts[0].Status, r3.Verdicts[0].Status)

	w, _ := Compose(harvester(), batcher())
	out("\n## pipeline: harvester ; batcher (N products, room Cap, retry budget R)")
	out("| instance | states | edges | CPU | result |")
	out("|---|---|---|---|---|")
	for _, in := range [][3]int64{{2, 2, 1}, {4, 4, 2}, {6, 6, 2}, {8, 8, 3}, {12, 12, 4}, {24, 24, 8}, {32, 32, 12}} {
		spec, _ := w.Spec(map[string]int64{"N": in[0], "Cap": in[1], "R": in[2]})
		var rep *macchina.Report[State, Event, Out]
		d := measure(func() {
			rep = macchina.Explore(spec, macchina.Options{Walks: -1, SkipLiveness: true, AllowUnanswered: true, MaxStates: 2_000_000})
		})
		out("| N=%d Cap=%d R=%d | %d | %d | %s | ok=%v complete=%v |", in[0], in[1], in[2], rep.States, rep.Edges, d.Round(time.Millisecond), rep.Err() == nil, rep.Complete)
	}
	var ag *AGReport
	d = measure(func() {
		ag, _ = AssumeGuarantee(harvester(), batcher(), []Constraint{Le(V(Sent("product")), V("N"))}, pipelineJoint, AGOptions{})
	})
	proven := 0
	for _, v := range ag.Verdicts {
		if v.Status == Proven {
			proven++
		}
	}
	out("| every N, Cap, R ≥ 0 (assume-guarantee, two stages) | – | – | %s | %d LPs, %d/%d proven |", d.Round(time.Millisecond), ag.A.LPs+ag.B.LPs, proven, len(ag.Verdicts))
	var mono *Report
	d = measure(func() { mono, _ = Check(w, Options{}) })
	proven = 0
	for _, v := range mono.Verdicts {
		if v.Status == Proven {
			proven++
		}
	}
	out("| every N, Cap, R ≥ 0 (symbolic on the product, no stages) | – | – | %s | %d LPs, %d/%d proven |", d.Round(time.Millisecond), mono.LPs, proven, len(mono.Verdicts))

	// the same proofs with the lp package's solvers
	for _, s := range []struct {
		name string
		lp   LPSolver
	}{{"lp package, reference simplex", LPPackage{}}, {"lp package, certificate pipeline", LPPackage{Options: lp.Options{Backend: lp.Certificates}}}} {
		var rr *Report
		d := measure(func() { rr, _ = Check(m, Options{Solver: s.lp}) })
		out("\nretry properties with %s: %s, %d LPs, %s", s.name, d.Round(time.Millisecond), rr.LPs, rr.Verdicts[0].Status)
	}
}
