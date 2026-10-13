// Package web holds MacchinaView, the machine page's renderer (macchina-view.js, macchina-view.css); this test checks
// that the files are there, that the README's contract is the one the JS documents, and, with node, renders an
// example in a fake DOM.
package web

import (
	"os"
	"os/exec"
	"regexp"
	"strings"
	"testing"
)

func read(t *testing.T, name string) string {
	t.Helper()
	b, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func TestTheFilesAreThere(t *testing.T) {
	js, css := read(t, "macchina-view.js"), read(t, "macchina-view.css")
	if !strings.Contains(js, "global.MacchinaView = { render }") {
		t.Error("macchina-view.js doesn't expose MacchinaView.render")
	}
	for _, never := range []string{"fetch(", "XMLHttpRequest", "import(", "http://", "https://"} {
		if strings.Contains(strings.ReplaceAll(js, "http://www.w3.org/2000/svg", ""), never) {
			t.Errorf("macchina-view.js has %q: the view loads nothing", never)
		}
	}
	if strings.Contains(css, "url(") || strings.Contains(css, "@import") {
		t.Error("macchina-view.css loads something")
	}
}

// Every field of the README's contract is a @property of the JS typedef.
func TestTheContractIsDocumented(t *testing.T) {
	readme := read(t, "README.md")
	_, rest, ok := strings.Cut(readme, "## The contract\n\n```\n")
	block, _, ok2 := strings.Cut(rest, "```")
	if !ok || !ok2 {
		t.Fatal("README.md: no contract block")
	}
	fields := map[string]bool{}
	for _, m := range regexp.MustCompile(`\b([a-z][a-zA-Z]*)\b\s*(?:[:,}\]]|$)`).FindAllStringSubmatch(block, -1) {
		fields[m[1]] = true
	}
	for _, kw := range []string{"text", "bool", "triggerId", "chipId", "type", "clock", "start"} {
		delete(fields, kw)
	}
	if len(fields) < 30 {
		t.Fatalf("only %d fields read from the contract block: %v", len(fields), fields)
	}
	js := read(t, "macchina-view.js")
	for f := range fields {
		if !regexp.MustCompile(`@property \{[^}]*\}+ \[?` + f + `\b`).MatchString(js) {
			t.Errorf("the contract's %q is not a @property of the typedef in macchina-view.js", f)
		}
	}
}

// Every key of LABELS, the view's words, is in the README's table and the Labels typedef; neither documents a key
// that isn't one.
func TestEveryLabelIsDocumented(t *testing.T) {
	js, readme := read(t, "macchina-view.js"), read(t, "README.md")
	_, rest, ok := strings.Cut(js, "const LABELS = {\n")
	block, _, ok2 := strings.Cut(rest, "\n  };")
	if !ok || !ok2 {
		t.Fatal("macchina-view.js: no LABELS block")
	}
	keys := map[string]bool{}
	for _, m := range regexp.MustCompile(`(?m)^    (\w+): `).FindAllStringSubmatch(block, -1) {
		keys[m[1]] = true
	}
	if len(keys) < 100 {
		t.Fatalf("only %d keys read from LABELS", len(keys))
	}
	_, typedef, ok := strings.Cut(js, "@typedef {Object} Labels")
	if !ok {
		t.Fatal("macchina-view.js: no Labels typedef")
	}
	typedef, _, _ = strings.Cut(typedef, "*/")
	_, table, ok := strings.Cut(readme, "## Labels\n")
	if !ok {
		t.Fatal("README.md: no Labels section")
	}
	table, _, _ = strings.Cut(table, "\n## ")
	for k := range keys {
		if !regexp.MustCompile(`@property \{string\} \[` + k + `\] `).MatchString(typedef) {
			t.Errorf("the label %q is not a @property of the Labels typedef", k)
		}
		if !strings.Contains(table, "| `"+k+"` |") {
			t.Errorf("the label %q is not in the README's Labels table", k)
		}
	}
	for _, m := range regexp.MustCompile(`@property \{string\} \[(\w+)\]`).FindAllStringSubmatch(typedef, -1) {
		if !keys[m[1]] {
			t.Errorf("the Labels typedef documents %q, not a key of LABELS", m[1])
		}
	}
	for _, m := range regexp.MustCompile("(?m)^\\| `(\\w+)` \\|").FindAllStringSubmatch(table, -1) {
		if !keys[m[1]] {
			t.Errorf("the README's Labels table documents %q, not a key of LABELS", m[1])
		}
	}
}

// No CSS rule names a colour: they all read a custom property declared in the :where(:root) block, and the README's
// Theme table documents each of those.
func TestEveryColourIsAVariable(t *testing.T) {
	css, readme := read(t, "macchina-view.css"), read(t, "README.md")
	_, rest, ok := strings.Cut(css, ":where(:root) {")
	defaults, rules, ok2 := strings.Cut(rest, "}")
	if !ok || !ok2 {
		t.Fatal("macchina-view.css: no :where(:root) block")
	}
	colour := regexp.MustCompile(`#[0-9a-fA-F]{3,8}\b|\b(?:rgba?|hsla?|hwb|lab|lch|oklab|oklch)\(|[\s:,](?:white|black|red|green|blue|gray|grey)(?:[\s;,)!]|$)`)
	for i, line := range strings.Split(rules, "\n") {
		if c := colour.FindString(line); c != "" {
			t.Errorf("macchina-view.css, line %d after the defaults: %q names a colour (%s); use a custom property", i+1, line, c)
		}
	}
	_, theme, ok := strings.Cut(readme, "## Theme\n")
	if !ok {
		t.Fatal("README.md: no Theme section")
	}
	vars := regexp.MustCompile(`(--[\w-]+):`).FindAllStringSubmatch(defaults, -1)
	if len(vars) < 25 {
		t.Fatalf("only %d variables in :where(:root)", len(vars))
	}
	for _, m := range vars {
		if !strings.Contains(theme, "| `"+m[1]+"` |") {
			t.Errorf("the variable %s is not in the README's Theme table", m[1])
		}
	}
}

func TestSmoke(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("no node")
	}
	out, err := exec.Command(node, "smoke.js").CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	t.Logf("%s", out)
}
