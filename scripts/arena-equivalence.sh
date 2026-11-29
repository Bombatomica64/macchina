#!/usr/bin/env bash
# arena-equivalence.sh [base]: runs the arena builder's equivalence corpus (kvasir's TestArenaEquivalenceDump) on base
# (default origin/splp/integration) and on the working tree, and compares the reports byte for byte: every arena's
# vertices, edges, obligations, states (JSON and bytes), paths and events, and Settle's answers with their solutions,
# certificates, policies and counterexamples (their states and recorded traces). The corpus is copied into base, with
# GameArena.State for a base that kept its states in GameArena.States. KEEP_DUMPS=<dir> keeps both dumps there.
set -euo pipefail
base=${1:-origin/splp/integration}
root=$(git rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/arena-eq.XXXXXX")
cleanup() {
	git -C "$root" worktree remove --force "$work/base" >/dev/null 2>&1 || true
	if [ -n "${KEEP_DUMPS:-}" ]; then
		mkdir -p "$KEEP_DUMPS" && cp -r "$work/old" "$work/new" "$KEEP_DUMPS/"
	fi
	rm -rf "$work"
}
trap cleanup EXIT
git -C "$root" worktree add -q --detach "$work/base" "$base"
cp "$root/kvasir/arena_equivalence_test.go" "$work/base/kvasir/"
if ! grep -q 'func (a \*GameArena\[W\]) State(' "$work/base"/kvasir/*.go; then
	cat >"$work/base/kvasir/arena_state_shim_test.go" <<'GO'
package kvasir

// State is GameArena.States[i], for a base that kept its states whole.
func (a *GameArena[W]) State(i int) SysState[W] { return a.States[i] }
GO
fi
mkdir -p "$work/old" "$work/new"
run() { # dir out
	(cd "$1" && ARENA_DUMP="$2" go test -p 1 -count=1 -timeout 60m -run '^TestArenaEquivalenceDump$' ./kvasir)
}
run "$work/base" "$work/old"
run "$root" "$work/new"
f=arena.jsonl
if cmp -s "$work/old/$f" "$work/new/$f"; then
	echo "$f: identical ($(wc -l <"$work/new/$f") reports, $(wc -c <"$work/new/$f") bytes)"
	exit 0
fi
echo "$f: DIFFERENT"
python3 - "$work/old/$f" "$work/new/$f" <<'PY' || true
import json, sys
old, new = (open(p).read().splitlines() for p in sys.argv[1:3])
print(f"  {len(old)} reports before, {len(new)} after")
for n, (a, b) in enumerate(zip(old, new)):
    if a != b:
        a, b = json.loads(a), json.loads(b)
        keys = [k for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]
        print(f"  first difference: report {n + 1} (seed {a.get('seed')}, max {a.get('max')}, live {a.get('live')}), keys {keys}")
        for k in keys[:3]:
            print(f"    {k} before: {json.dumps(a.get(k))[:400]}")
            print(f"    {k} after:  {json.dumps(b.get(k))[:400]}")
        break
PY
exit 1
