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
