//go:build race

package kvasir

// With the race detector, explorations run several times slower: fewer random systems.
func init() { seeds = 60 }
