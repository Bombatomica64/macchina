package symbolic

import (
	"encoding/json"
	"strings"
	"testing"
)

// overflowingGuardModel's reducer leaves int64 in a guard on searched instances: x = N·2⁶⁰ fits int64 for N ≤ 7, the
// guard 8x ≤ 0 does not for N ≥ 1. "spin" is an infinite run, so termination is false (at N = 0 already).
func overflowingGuardModel() *Model {
	return &Model{
		Name: "guard overflow", Params: []string{"N"}, Vars: []string{"x"},
		Assume:    []Constraint{Ge(V("N"), K(0))},
		Locations: []string{"loop", "done"},
		Init:      []Init{{Loc: "loop", Set: map[string]Expr{"x": V("N").Times(1 << 60)}}},
		Transitions: []Transition{
			{Event: "spin", From: "loop", To: "loop"},
			{Event: "chk", From: "loop", To: "done", Guard: []Constraint{Le(V("x").Times(8), K(0))}},
		},
		Terminal:   []string{"done"},
		Properties: []Property{{Name: "x>=0", Must: []Constraint{Ge(V("x"), K(0))}}},
	}
}

// An int64 overflow of the reducer during the counterexample search (here in a guard, which refuteSettle once
// evaluated outside its recover) leaves the claims it touches Unknown, with the overflow in the reason; the check
// itself never panics.
func TestOverflowDuringRefutationIsUnknownNotACrash(t *testing.T) {
	m := overflowingGuardModel()
	var rep *Report
	func() {
		defer func() {
			if p := recover(); p != nil {
				t.Fatalf("Terminates panics: %v", p)
			}
		}()
		var err error
		if rep, err = Terminates(m, nil, Options{}); err != nil {
			t.Fatal(err)
		}
	}()
	if v, _ := rep.Verdict(ClaimTerminates); v.Status != Disproven {
		t.Errorf("the spin loop at N = 0 should disprove termination: %v", v)
	}
	v, _ := rep.Verdict(ClaimTargetReachable)
	if v.Status != Unknown || !strings.Contains(v.Reason, "int64 overflow") {
		t.Errorf("AG EF: want Unknown with the overflow in the reason, got %s (%s)", v.Status, v.Reason)
	}
	// an initial state outside int64 on a given instance: that instance tells nothing, no error, no panic
	for name, run := range map[string]func() (*Report, error){
		"Check":      func() (*Report, error) { return Check(m, Options{Instances: []map[string]int64{{"N": 8}}}) },
		"Terminates": func() (*Report, error) { return Terminates(m, nil, Options{Instances: []map[string]int64{{"N": 8}}}) },
		"Within": func() (*Report, error) {
			return Within(m, nil, V("N"), Options{Instances: []map[string]int64{{"N": 8}}})
		},
	} {
		rep, err := run()
		if err != nil {
			t.Errorf("%s on an instance whose initial state overflows: %v", name, err)
			continue
		}
		for _, v := range rep.Verdicts {
			if v.Status == Disproven {
				t.Errorf("%s: %s Disproven on an instance that tells nothing", name, v.Claim)
			}
		}
	}
}

// Decoding an untrusted certificate and checking it never panics: a null coefficient (which
// once reached big.Int.Sign on nil), null multipliers, a null constant.
func TestCertificateDecodingNeverPanics(t *testing.T) {
	m := retryModel(false)
	for _, js := range []string{
		`{"model":"x","invariant":{"all":[{"e":{"c":{"x":null},"k":0}}]},"obligations":{}}`,
		`{"model":"x","invariant":{"all":[{"e":{"c":{"attempt":1}}}]},"obligations":{}}`,
		`{"model":"x","invariant":{},"obligations":{"init/0/0":{"y":null}}}`,
		`{"model":"x","termination":{"target":null,"levels":[null],"level":[0,0,0,0,0,0,0,0,0,0,0,0]},"obligations":null}`,
	} {
		func() {
			defer func() {
				if p := recover(); p != nil {
					t.Errorf("%s: panics: %v", js, p)
				}
			}()
			var c Certificate
			if err := json.Unmarshal([]byte(js), &c); err != nil {
				return
			}
			c.Model = m.Hash()
			_ = CheckCertificate(m, &c) // a certificate claiming nothing is valid: only no panic is required
		}()
	}
	var e Expr
	if err := json.Unmarshal([]byte(`{"c":{"x":null},"k":1}`), &e); err == nil {
		t.Errorf("a null coefficient decoded: %v", e)
	}
}

// FuzzCertificate: any bytes, decoded as a certificate of the retry model (its hash forced) and checked, give an
// error or a valid certificate, never a panic or a hang (rationals are parsed with a bounded, strict syntax).
// `go test ./symbolic -run '^$' -fuzz FuzzCertificate -fuzztime 2m`.
func FuzzCertificate(f *testing.F) {
	m := retryModel(false)
	for _, run := range []func() (*Report, error){
		func() (*Report, error) { return Check(m, Options{}) },
		func() (*Report, error) { return Terminates(m, nil, Options{}) },
		func() (*Report, error) { return Within(m, nil, V("L"), Options{}) },
	} {
		rep, err := run()
		if err != nil || rep.Certificate == nil {
			f.Fatalf("%v %v", err, rep)
		}
		b, _ := json.Marshal(rep.Certificate)
		f.Add(b)
	}
	f.Add([]byte(`{"model":"x","invariant":{"all":[{"e":{"c":{"x":null},"k":0}}]},"obligations":{}}`))
	f.Add([]byte(`{"termination":{"target":["done"],"levels":[{"idle":{"c":{"left":"1e999999999"},"k":"0x10"}}],"level":[0]}}`))
	f.Fuzz(func(t *testing.T, b []byte) {
		var c Certificate
		if json.Unmarshal(b, &c) != nil {
			return
		}
		c.Model = m.Hash()
		_ = CheckCertificate(m, &c)
	})
}
