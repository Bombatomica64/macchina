//go:build !race

package kvasir

// raceOn: built with the race detector (seenShard.touch reads nothing).
const raceOn = false
