#!/usr/bin/env python3
"""Apply each mutant of mutants.py, run the package's tests and the audit tests, restore. Writes results.json.

usage: run_mutants.py [ids...]   (run from the repository root; nice -n 10, GOMAXPROCS=4)
"""
import json, os, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants import MUTANTS  # noqa: E402

AUDIT_RUN = {"lp/check.go": "TestLP", "game/certificate.go": "TestGame", "symbolic/certificate.go": "TestSymbolic"}
ENV = dict(os.environ, GOMAXPROCS="4", AUDIT_NO_PY="1")


def go(*args, timeout=900):
    try:
        p = subprocess.run(["nice", "-n", "10", "go", *args], capture_output=True, text=True, timeout=timeout, env=ENV)
        return p.returncode, (p.stdout + p.stderr)
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def first_fail(out):
    for line in out.splitlines():
        if line.startswith("--- FAIL") or "panic:" in line:
            return line.strip()[:120]
    return out.strip().splitlines()[-1][:120] if out.strip() else ""


def main():
    want = set(sys.argv[1:])
    path = "audit/mutants/results.json"
    results = json.load(open(path)) if os.path.exists(path) else {}
    for mid, f, old, new, occ, what in MUTANTS:
        if want and mid not in want:
            continue
        src = open(f).read()
        parts = src.split(old)
        if len(parts) <= occ + 1:
            results[mid] = {"file": f, "what": what, "status": "PATTERN-NOT-FOUND"}
            print(mid, "PATTERN NOT FOUND", flush=True)
            continue
        mutated = old.join(parts[: occ + 1]) + new + old.join(parts[occ + 1 :])
        open(f, "w").write(mutated)
        t0 = time.time()
        try:
            pkg = "./" + os.path.dirname(f)
            rc, out = go("build", pkg)
            if rc != 0:
                results[mid] = {"file": f, "what": what, "status": "COMPILE-ERROR", "detail": out[-300:]}
                print(mid, "COMPILE ERROR", out[-200:], flush=True)
                continue
            rc_pkg, out_pkg = go("test", "-p", "2", "-count=1", "-failfast", "-timeout", "600s", pkg)
            rc_aud, out_aud = go("test", "-p", "2", "-count=1", "-failfast", "-timeout", "600s", "-run", AUDIT_RUN[f], "./audit")
            results[mid] = {"file": f, "what": what, "status": "RUN",
                            "killed_pkg": rc_pkg != 0, "pkg_detail": first_fail(out_pkg) if rc_pkg else "",
                            "killed_audit": rc_aud != 0, "audit_detail": first_fail(out_aud) if rc_aud else "",
                            "seconds": round(time.time() - t0)}
            print(mid, "pkg", "KILLED" if rc_pkg else "survived", "| audit", "KILLED" if rc_aud else "survived",
                  "|", what, flush=True)
        finally:
            subprocess.run(["git", "checkout", "--", f], check=True)
            json.dump(results, open(path, "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
