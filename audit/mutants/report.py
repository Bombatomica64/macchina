#!/usr/bin/env python3
"""Render results.json (run_mutants.py) as the mutant table of RESULTS.md (stdout)."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants import MUTANTS  # noqa: E402

r = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")))
for f in ("lp/check.go", "game/certificate.go", "symbolic/certificate.go"):
    ms = [m for m in MUTANTS if m[1] == f]
    run = [m for m in ms if r.get(m[0], {}).get("status") == "RUN"]
    kp = sum(r[m[0]]["killed_pkg"] for m in run)
    ka = sum(r[m[0]]["killed_audit"] for m in run)
    both = sum(r[m[0]]["killed_pkg"] or r[m[0]]["killed_audit"] for m in run)
    print(f"\n### {f}: {len(ms)} mutants, {len(run)} ran; killed by package tests {kp}, by audit tests {ka}, by either {both}\n")
    print("| id | mutant | package tests | audit tests |")
    print("|---|---|---|---|")
    for m in ms:
        x = r.get(m[0], {})
        if x.get("status") != "RUN":
            print(f"| {m[0]} | {m[5]} | {x.get('status', 'not run')} | |")
            continue
        k = lambda b: "killed" if b else "**SURVIVED**"
        print(f"| {m[0]} | {m[5]} | {k(x['killed_pkg'])} | {k(x['killed_audit'])} |")
