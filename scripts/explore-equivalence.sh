#!/usr/bin/env bash
# explore-equivalence.sh [base]: runs the explorers' equivalence corpus (TestEquivalenceDump in the root package and in
# kvasir) on base (default origin/main) and on the working tree, and compares the reports byte for byte: every count,
# verdict, violation and counterexample trace. The corpus's test files are copied into base, so it may predate them.
set -euo pipefail
base=${1:-origin/main}
root=$(git rev-parse --show-toplevel)
work=$(mktemp -d "${TMPDIR:-/tmp}/explore-eq.XXXXXX")
cleanup() {
	git -C "$root" worktree remove --force "$work/base" >/dev/null 2>&1 || true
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
		diff <(head -c 200000 "$work/old/$f") <(head -c 200000 "$work/new/$f") | head -20 || true
		status=1
	fi
done
exit $status
