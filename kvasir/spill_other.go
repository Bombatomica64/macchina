//go:build !unix

package kvasir

// Without mmap (not unix), Whole.Dir is ignored: everything stays in memory.

type spill struct{ dir string }

func newSpill(dir string) *spill { return &spill{} }

func (sp *spill) on() bool { return false }

func spillArray[T any](_ *spill, n int) ([]T, error) { return make([]T, n), nil }

func release[T any](*spill, []T) {}

func (sp *spill) releaseAll() {}

type edgeLog struct{ mem []byte }

func newEdgeLog(*spill) (*edgeLog, error) { return &edgeLog{}, nil }

func (l *edgeLog) write(b []byte) error { l.mem = append(l.mem, b...); return nil }

func (l *edgeLog) bytes(*spill) ([]byte, error) { return l.mem, nil }
