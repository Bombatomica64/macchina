package symbolic

import (
	"testing"

	"github.com/Bombatomica64/macchina"
)

// A two-stage pipeline shaped like the reference system's Idunn batches (cmd/app/lifecycle_idunn_batches_test.go): a
// harvester publishes N products, one event each; the batcher takes them, sends each in a request that costs one
// unit of the room (Cap requests), a request that fails puts its product back, within a retry budget R, after which
// the product fails. The reference system checks "the batches never pass the model's caps" and "a product is sent at most
// max_attempts times" on worlds of 1 to 4 products, a room of 1 or 1000; here they are proven for every N, Cap, R.

func harvester() *Model {
	N, i := V("N"), V("i")
	return &Model{
		Name:        "harvester",
		Params:      []string{"N"},
		Vars:        []string{"i"},
		Assume:      []Constraint{Ge(N, K(0))},
		Locations:   []string{"run"},
		Init:        []Init{{Loc: "run", Set: map[string]Expr{"i": K(0)}}},
		Transitions: []Transition{{Event: "harvest", From: "run", To: "run", Guard: []Constraint{Lt(i, N)}, Update: map[string]Expr{"i": i.Plus(1)}, Emits: []string{"product"}}},
		Quiescent:   []string{"run"},
		Properties:  []Property{{Name: "at most N harvested", Must: []Constraint{Le(i, N)}}},
	}
}

// batcher takes "product" events (Input). Its own parameter N is the products it is sized for: a stage-local
// assumption, the same N as the harvester's by name.
func batcher() *Model {
	N, Cap, R := V("N"), V("Cap"), V("R")
	w, f, d, x, room, spent, retries, got := V("waiting"), V("inflight"), V("done"), V("failed"), V("room"), V("spent"), V("retries"), V("received")
	send := []Output{{Kind: macchina.KindCommand, Name: "Send"}}
	return &Model{
		Name:      "batcher",
		Params:    []string{"N", "Cap", "R"},
		Vars:      []string{"received", "waiting", "inflight", "done", "failed", "room", "spent", "retries"},
		Assume:    []Constraint{Ge(N, K(0)), Ge(Cap, K(0)), Ge(R, K(0))},
		Locations: []string{"run"},
		Init: []Init{{Loc: "run", Set: map[string]Expr{"received": K(0), "waiting": K(0), "inflight": K(0), "done": K(0),
			"failed": K(0), "room": Cap, "spent": K(0), "retries": K(0)}}},
		Transitions: []Transition{
			{Event: "product", From: "run", To: "run", Input: "product", Update: map[string]Expr{"received": got.Plus(1), "waiting": w.Plus(1)}},
			{Event: "send", From: "run", To: "run", Guard: []Constraint{Ge(w, K(1)), Ge(room, K(1))},
				Update: map[string]Expr{"waiting": w.Plus(-1), "inflight": f.Plus(1), "room": room.Plus(-1), "spent": spent.Plus(1)}, Outputs: send},
			{Event: "ok", From: "run", To: "run", Guard: []Constraint{Ge(f, K(1))}, Update: map[string]Expr{"inflight": f.Plus(-1), "done": d.Plus(1)}},
			{Event: "err", From: "run", To: "run", Guard: []Constraint{Ge(f, K(1)), Lt(retries, R)},
				Update: map[string]Expr{"inflight": f.Plus(-1), "waiting": w.Plus(1), "retries": retries.Plus(1)}},
			{Event: "err", From: "run", To: "run", Guard: []Constraint{Ge(f, K(1)), Ge(retries, R)}, Update: map[string]Expr{"inflight": f.Plus(-1), "failed": x.Plus(1)}},
		},
		Quiescent: []string{"run"},
		Answers:   map[string][]string{"Send": {"ok", "err"}},
		Properties: []Property{
			{Name: "the requests never pass the caps", Must: []Constraint{Le(spent, Cap)}},
			{Name: "retries within the budget", Must: []Constraint{Le(retries, R)}},
			{Name: "every product taken is accounted for", Must: []Constraint{Eq(w.Add(f).Add(d).Add(x), got)}},
			{Name: "the buffer holds at most N", Must: []Constraint{Le(w.Add(f), N)}},
		},
	}
}

var pipelineJoint = []Property{
	{Name: "every product taken was harvested", Must: []Constraint{Le(V("received"), V("i"))}},
	{Name: "nothing is lost between the stages", Must: []Constraint{Eq(V("waiting").Add(V("inflight")).Add(V("done")).Add(V("failed")).Add(V(Queue("product"))), V("i"))}},
}

func TestPipelineByAssumeGuarantee(t *testing.T) {
	a, b := harvester(), batcher()
	contract := []Constraint{Le(V(Sent("product")), V("N"))}
	rep, err := AssumeGuarantee(a, b, contract, pipelineJoint, AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, v := range rep.Verdicts {
		t.Logf("%-55s %s %s", v.Claim, v.Status, v.Reason)
		if v.Status != Proven {
			t.Errorf("%s: %s %s", v.Claim, v.Status, v.Reason)
		}
	}
	if err := CheckAG(a, b, rep.Certificate, pipelineJoint); err != nil {
		t.Fatal(err)
	}
	// a joint property the certificate does not claim is rejected
	bad := *rep.Certificate
	bad.Joint = append(bad.Joint, "made up")
	if CheckAG(a, b, &bad, pipelineJoint) == nil {
		t.Fatal("an unknown joint claim should be rejected")
	}
}

// A contract A does not keep is disproven on A (with a counterexample of A's reducer, its counters added), and B's
// properties are then not proven.
func TestPipelineWrongContractIsCaught(t *testing.T) {
	a, b := harvester(), batcher()
	contract := []Constraint{Le(V(Sent("product")), V("N").Plus(-1))} // one fewer than A sends
	rep, err := AssumeGuarantee(a, b, contract, nil, AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	v, _ := rep.Verdict(ClaimContract)
	if v.Status != Disproven || v.Counterexample == nil {
		t.Fatalf("contract: %s %s", v.Status, v.Reason)
	}
	for _, v := range rep.Verdicts {
		if v.Status == Proven && v.Claim != "a: property: at most N harvested" && v.Claim != "a: deterministic" {
			t.Errorf("%s proven on a broken contract", v.Claim)
		}
	}
}

// A contract too weak for a property of B leaves it Unknown: B fed by it can overflow its buffer, but the whole
// can't, so no counterexample shows on the whole and B's side's own counterexample (spurious) is not reported.
func TestPipelineWeakContractIsUnknownNotDisproven(t *testing.T) {
	a, b := harvester(), batcher()
	rep, err := AssumeGuarantee(a, b, []Constraint{Ge(V(Sent("product")), K(0))}, nil, AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	v, _ := rep.Verdict("b: property: the buffer holds at most N")
	if v.Status != Unknown {
		t.Fatalf("buffer: %s %s", v.Status, v.Reason)
	}
	t.Log(v.Reason)
}

// A real bug in B shows on the whole: a batcher that does not charge the room on a send passes its cap.
func TestPipelineBugIsDisprovenOnTheWhole(t *testing.T) {
	a, b := harvester(), batcher()
	b.Transitions[1].Update = map[string]Expr{"waiting": V("waiting").Plus(-1), "inflight": V("inflight").Plus(1), "spent": V("spent").Plus(1)}
	rep, err := AssumeGuarantee(a, b, []Constraint{Le(V(Sent("product")), V("N"))}, nil, AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	v, _ := rep.Verdict("b: property: the requests never pass the caps")
	if v.Status != Disproven || v.Counterexample == nil {
		t.Fatalf("caps: %s %s", v.Status, v.Reason)
	}
	t.Logf("%v\n%s", v.Counterexample.Params, v.Counterexample.Trace)
}

// The whole, explored by macchina on every instance it can finish, never breaks what was proven for all.
func TestPipelineWholeAgrees(t *testing.T) {
	w, err := Compose(harvester(), batcher())
	if err != nil {
		t.Fatal(err)
	}
	for n := int64(0); n <= 3; n++ {
		for c := int64(0); c <= 3; c++ {
			for r := int64(0); r <= 2; r++ {
				spec, err := w.Spec(map[string]int64{"N": n, "Cap": c, "R": r})
				if err != nil {
					t.Fatal(err)
				}
				rep := macchina.Explore(spec, macchina.Options{Walks: -1, SkipLiveness: true, AllowUnanswered: true})
				if err := rep.Err(); err != nil || !rep.Complete {
					t.Fatalf("N=%d Cap=%d R=%d: %v (complete %v)", n, c, r, err, rep.Complete)
				}
			}
		}
	}
}
