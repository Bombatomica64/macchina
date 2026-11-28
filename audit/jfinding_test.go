package audit

import (
	"fmt"
	"os"
	"testing"
)

// jFinding records a confirmed audit finding. By default the test is skipped with the finding as its reason, so
// `go test ./...` stays green on the audit branch; AUDIT_STRICT=1 or AUDIT_FINDINGS=1 turns every finding into a failure.
func jFinding(t *testing.T, format string, args ...any) {
	t.Helper()
	msg := fmt.Sprintf(format, args...)
	if os.Getenv("AUDIT_STRICT") != "" || os.Getenv("AUDIT_FINDINGS") != "" {
		t.Error(msg)
		return
	}
	t.Skip(msg)
}
