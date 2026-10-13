package macchina_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

func TestCheckGoldenDetectsStaleFile(t *testing.T) {
	path := filepath.Join(t.TempDir(), "d.mmd")
	if err := macchina.CheckGolden(path, []byte("x\n")); err == nil || !strings.Contains(err.Error(), "does not exist") {
		t.Fatalf("missing file: %v", err)
	}
	t.Setenv(macchina.UpdateEnv, "1")
	if err := macchina.CheckGolden(path, []byte("x\n")); err != nil {
		t.Fatal(err)
	}
	t.Setenv(macchina.UpdateEnv, "")
	if err := macchina.CheckGolden(path, []byte("y\n")); err == nil || !strings.Contains(err.Error(), "stale") {
		t.Fatalf("stale file: %v", err)
	}
	if b, _ := os.ReadFile(path); string(b) != "x\n" {
		t.Fatal("a failing check must not rewrite the file")
	}
}

func TestMermaidQuotesOddPhaseNames(t *testing.T) {
	var b macchina.DiagramBuilder
	b.Initial("waiting for lock")
	b.Observe("waiting for lock", "Granted", "end")
	b.Terminal("end")
	want := `stateDiagram-v2
    state "end" as p0_end
    state "waiting for lock" as waiting_for_lock
    [*] --> waiting_for_lock
    waiting_for_lock --> p0_end : Granted
    p0_end --> [*]
`
	if got := string(b.Diagram().Mermaid()); got != want {
		t.Fatalf("got\n%s", got)
	}
}
