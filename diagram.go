package macchina

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// Transition is an observed move between two phases. Count is the number of
// state-level transitions (or trace steps) that produced it.
type Transition struct {
	From  string `json:"from"`
	To    string `json:"to"`
	Event string `json:"event"`
	Count int    `json:"count"`
}

// Diagram is the phase graph of a machine: the phases seen and the
// transitions between them, labelled by event name. All slices are sorted.
type Diagram struct {
	Phases      []string     `json:"phases"`
	Initial     []string     `json:"initial"`
	Terminal    []string     `json:"terminal"`
	Transitions []Transition `json:"transitions"`
}

// DiagramBuilder accumulates phases and transitions. The zero value is ready.
type DiagramBuilder struct {
	phases, initial, terminal map[string]bool
	counts                    map[[3]string]int
}

func (b *DiagramBuilder) init() {
	if b.phases == nil {
		b.phases, b.initial, b.terminal = map[string]bool{}, map[string]bool{}, map[string]bool{}
		b.counts = map[[3]string]int{}
	}
}

// Initial marks p as an initial phase.
func (b *DiagramBuilder) Initial(p string) { b.init(); b.phases[p], b.initial[p] = true, true }

// Terminal marks p as a terminal phase.
func (b *DiagramBuilder) Terminal(p string) { b.init(); b.phases[p], b.terminal[p] = true, true }

// Observe records one transition from phase from to phase to on event.
func (b *DiagramBuilder) Observe(from, event, to string) {
	b.init()
	b.phases[from], b.phases[to] = true, true
	b.counts[[3]string{from, to, event}]++
}

// Diagram returns the accumulated diagram, sorted.
func (b *DiagramBuilder) Diagram() Diagram {
	b.init()
	d := Diagram{Phases: sortedKeys(b.phases), Initial: sortedKeys(b.initial), Terminal: sortedKeys(b.terminal), Transitions: []Transition{}}
	for k, n := range b.counts {
		d.Transitions = append(d.Transitions, Transition{k[0], k[1], k[2], n})
	}
	slices.SortFunc(d.Transitions, func(a, b Transition) int {
		return strings.Compare(a.From+"\x00"+a.To+"\x00"+a.Event, b.From+"\x00"+b.To+"\x00"+b.Event)
	})
	return d
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}

// JSON returns the diagram as indented JSON with a trailing newline.
func (d Diagram) JSON() []byte {
	b, _ := json.MarshalIndent(d, "", "  ")
	return append(b, '\n')
}

// Mermaid returns the diagram as a Mermaid stateDiagram-v2. Events between the
// same pair of phases share one edge; counts are left out so the text only
// changes when the shape of the machine does.
func (d Diagram) Mermaid() []byte {
	var w bytes.Buffer
	w.WriteString("stateDiagram-v2\n")
	ids := mermaidIDs(d.Phases)
	for _, p := range d.Phases {
		if ids[p] != p {
			fmt.Fprintf(&w, "    state \"%s\" as %s\n", strings.ReplaceAll(p, `"`, "'"), ids[p])
		}
	}
	for _, p := range d.Initial {
		fmt.Fprintf(&w, "    [*] --> %s\n", ids[p])
	}
	var events []string
	for i, t := range d.Transitions {
		events = append(events, t.Event)
		if i+1 < len(d.Transitions) && d.Transitions[i+1].From == t.From && d.Transitions[i+1].To == t.To {
			continue
		}
		label := strings.NewReplacer("\n", " ", ";", ",").Replace(strings.Join(events, ", "))
		fmt.Fprintf(&w, "    %s --> %s : %s\n", ids[t.From], ids[t.To], label)
		events = events[:0]
	}
	for _, p := range d.Terminal {
		fmt.Fprintf(&w, "    %s --> [*]\n", ids[p])
	}
	return w.Bytes()
}

var mermaidReserved = map[string]bool{"state": true, "note": true, "end": true, "direction": true, "class": true, "classDef": true}

func mermaidIDs(phases []string) map[string]string {
	ids, used := map[string]string{}, map[string]bool{}
	for i, p := range phases {
		id := strings.Map(func(r rune) rune {
			if r == '_' || r >= '0' && r <= '9' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' {
				return r
			}
			return '_'
		}, p)
		if id == "" || used[id] || mermaidReserved[id] || id[0] >= '0' && id[0] <= '9' {
			id = fmt.Sprintf("p%d_%s", i, id)
		}
		ids[p], used[id] = id, true
	}
	return ids
}

// UpdateEnv names the environment variable that makes CheckGolden rewrite
// stale files instead of failing.
const UpdateEnv = "MACCHINA_UPDATE"

// CheckGolden compares got with the committed file at path. It fails when the
// file is missing or differs, unless MACCHINA_UPDATE=1, in which case it
// writes got and succeeds. Use it in a test to keep a committed diagram in
// sync with the machine.
func CheckGolden(path string, got []byte) error {
	if os.Getenv(UpdateEnv) == "1" {
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			return err
		}
		return os.WriteFile(path, got, 0o644)
	}
	want, err := os.ReadFile(path)
	if errors.Is(err, os.ErrNotExist) {
		return fmt.Errorf("macchina: %s does not exist; run the test with %s=1 to create it", path, UpdateEnv)
	}
	if err != nil {
		return err
	}
	if !bytes.Equal(want, got) {
		return fmt.Errorf("macchina: %s is stale; run the test with %s=1 to regenerate it\n--- committed\n%s--- current\n%s", path, UpdateEnv, want, got)
	}
	return nil
}
