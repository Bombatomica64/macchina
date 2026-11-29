// Package longtest is the one switch between the default test suite and the long one.
//
// The default suite (`go test ./...`, and `go test -race ./...` in CI) runs every test, the large randomized
// comparisons and the long demonstrations included, at a size that keeps the whole suite to minutes. With
// MACCHINA_LONG=1 the same tests run at their full size (thousands of random arenas and systems, the demo's whole
// policy search): `MACCHINA_LONG=1 go test -timeout 3h ./...`. Nothing is skipped either way; only sizes change.
package longtest

import "os"

// Enabled reports whether the long suite is requested (MACCHINA_LONG=1).
func Enabled() bool { return os.Getenv("MACCHINA_LONG") == "1" }

// Size is short in the default suite and long under MACCHINA_LONG=1.
func Size[N ~int | ~int64 | ~uint64](short, long N) N {
	if Enabled() {
		return long
	}
	return short
}
