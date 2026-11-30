//go:build unix

package kvasir

import (
	"bufio"
	"fmt"
	"os"
	"sync"
	"syscall"
	"unsafe"
)

// spill keeps what an exploration reads only after it, or only to rebuild a path, in files under dir mapped into
// memory (Whole.Dir): the edges, the nodes, a stage's weights, and the arrays of the passes after the exploration (the
// backward pass, the interface). The kernel keeps their pages in its cache and writes them out when memory runs short,
// so they count neither in the Go heap (MaxHeap) nor against the memory left to the fingerprints, the one table the
// exploration reads at random while it runs. Each file is removed once mapped: its space is the disk's until it is
// unmapped (release), or the process ends.
//
// What goes in a file is pointer-free (the integers, the floats, wnode): the garbage collector never reads it.
type spill struct {
	dir  string
	mu   sync.Mutex
	maps map[unsafe.Pointer][]byte // by the first byte, every mapping not yet released
}

func newSpill(dir string) *spill {
	return &spill{dir: dir, maps: map[unsafe.Pointer][]byte{}}
}

// on says the exploration spills: a directory was given.
func (sp *spill) on() bool { return sp != nil && sp.dir != "" }

// mapFile maps size bytes of f into memory, read-write and shared with the file (prot) and records the mapping.
func (sp *spill) mapFile(f *os.File, size, prot int) ([]byte, error) {
	b, err := syscall.Mmap(int(f.Fd()), 0, size, prot, syscall.MAP_SHARED)
	if err != nil {
		return nil, fmt.Errorf("kvasir: mapping %s (%d bytes): %w", f.Name(), size, err)
	}
	sp.mu.Lock()
	sp.maps[unsafe.Pointer(&b[0])] = b
	sp.mu.Unlock()
	return b, nil
}

// spillArray is n zero values of T: in memory without a directory, else in a file of the directory mapped into
// memory (sparse: a page takes disk once written).
func spillArray[T any](sp *spill, n int) ([]T, error) {
	size := n * int(unsafe.Sizeof(*new(T)))
	if !sp.on() || size == 0 {
		return make([]T, n), nil
	}
	f, err := os.CreateTemp(sp.dir, "kvasir-*")
	if err != nil {
		return nil, fmt.Errorf("kvasir: spilling: %w", err)
	}
	defer f.Close()
	defer os.Remove(f.Name())
	if err := f.Truncate(int64(size)); err != nil {
		return nil, fmt.Errorf("kvasir: spilling %d bytes: %w", size, err)
	}
	b, err := sp.mapFile(f, size, syscall.PROT_READ|syscall.PROT_WRITE)
	if err != nil {
		return nil, err
	}
	return unsafe.Slice((*T)(unsafe.Pointer(&b[0])), n), nil
}

// release unmaps a, if it is a mapping of sp's; an array in memory is left to the garbage collector.
func release[T any](sp *spill, a []T) {
	if !sp.on() || len(a) == 0 {
		return
	}
	p := unsafe.Pointer(&a[:1][0])
	sp.mu.Lock()
	b, ok := sp.maps[p]
	delete(sp.maps, p)
	sp.mu.Unlock()
	if ok {
		syscall.Munmap(b)
	}
}

// releaseAll unmaps every mapping of sp's not yet released.
func (sp *spill) releaseAll() {
	if !sp.on() {
		return
	}
	sp.mu.Lock()
	defer sp.mu.Unlock()
	for p, b := range sp.maps {
		syscall.Munmap(b)
		delete(sp.maps, p)
	}
}

// edgeLog is a worker's edges: appended to in memory, or, spilling, written to a file through a buffer and mapped
// back, read-only, once the exploration is over (bytes), so the passes after it read them as they read memory.
type edgeLog struct {
	mem  []byte
	f    *os.File
	w    *bufio.Writer
	size int
}

func newEdgeLog(sp *spill) (*edgeLog, error) {
	if !sp.on() {
		return &edgeLog{}, nil
	}
	f, err := os.CreateTemp(sp.dir, "kvasir-edges-*")
	if err != nil {
		return nil, fmt.Errorf("kvasir: spilling the edges: %w", err)
	}
	os.Remove(f.Name()) // the file stays open, its space the disk's until it is closed and unmapped
	return &edgeLog{f: f, w: bufio.NewWriterSize(f, 1<<20)}, nil
}

// write appends b (a node's record), or reports the file's error.
func (l *edgeLog) write(b []byte) error {
	if l.f == nil {
		l.mem = append(l.mem, b...)
		return nil
	}
	n, err := l.w.Write(b)
	l.size += n
	return err
}

// bytes are the edges written, in memory or mapped from the file.
func (l *edgeLog) bytes(sp *spill) ([]byte, error) {
	if l.f == nil || l.size == 0 {
		return l.mem, nil
	}
	if err := l.w.Flush(); err != nil {
		return nil, fmt.Errorf("kvasir: spilling the edges: %w", err)
	}
	b, err := sp.mapFile(l.f, l.size, syscall.PROT_READ)
	l.f.Close()
	l.f, l.mem = nil, b
	return b, err
}
