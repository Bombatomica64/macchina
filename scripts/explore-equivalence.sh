#!/usr/bin/env bash
# explore-equivalence.sh [base]: runs the explorers' equivalence corpus (TestEquivalenceDump in the root package and in
# kvasir) on base (default origin/main) and on the working tree, and compares the reports byte for byte: every count,
# verdict, violation and counterexample trace of macchina.Explore, System.Check, CheckWhole (at 3,000 and 20,000
# states, one worker: its order is then fixed), CheckStageKept's interfaces and Explored.CheckIgnores. The corpus's
# test files are copied into base, so it may predate them. KEEP_DUMPS=<dir> keeps both dumps there.
set -euo pipefail
base=${1:-origin/main}
root=$(git rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/explore-eq.XXXXXX")
cleanup() {
	git -C "$root" worktree remove --force "$work/base" >/dev/null 2>&1 || true
	if [ -n "${KEEP_DUMPS:-}" ]; then
		mkdir -p "$KEEP_DUMPS" && cp -r "$work/old" "$work/new" "$KEEP_DUMPS/"
	fi
	rm -rf "$work"
}
trap cleanup EXIT
git -C "$root" worktree add -q --detach "$work/base" "$base"
cp "$root/equivalence_test.go" "$work/base/equivalence_test.go"
cp "$root/kvasir/equivalence_test.go" "$work/base/kvasir/equivalence_test.go"
mkdir -p "$work/old" "$work/new"
run() { # dir out
	(cd "$1" && EXPLORE_DUMP="$2" go test -p 1 -count=1 -timeout 60m -run '^TestEquivalenceDump$' . ./kvasir)
}
run "$work/base" "$work/old"
run "$root" "$work/new"
status=0
for f in macchina.jsonl kvasir.jsonl; do
	if cmp -s "$work/old/$f" "$work/new/$f"; then
		echo "$f: identical ($(wc -l <"$work/new/$f") reports, $(wc -c <"$work/new/$f") bytes)"
	else
		echo "$f: DIFFERENT"
		python3 - "$work/old/$f" "$work/new/$f" <<'PY' || true
import json, sys
old, new = (open(p).read().splitlines() for p in sys.argv[1:3])
print(f"  {len(old)} reports before, {len(new)} after")
for n, (a, b) in enumerate(zip(old, new)):
    if a != b:
        a, b = json.loads(a), json.loads(b)
        keys = [k for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]
        print(f"  first difference: report {n + 1} (seed {a.get('seed')}, max {a.get('max')}), keys {keys}")
        for k in keys[:3]:
            print(f"    {k} before: {json.dumps(a.get(k))[:400]}")
            print(f"    {k} after:  {json.dumps(b.get(k))[:400]}")
        break
PY
		status=1
	fi
done
exit $status
