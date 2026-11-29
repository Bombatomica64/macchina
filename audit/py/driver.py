#!/usr/bin/env python3
"""Batch driver for the independent Python tools (audit only).

usage: python3 -I driver.py TOOLS_DIR JOBS.jsonl RESULTS.jsonl
Each job line is {"id":..., "op": "check"|"lp_solve"|"game_solve"|"tropical_solve", ...}; each result line is
{"id":..., "ok": bool, ...}. Exceptions (including refsolve's internal assertions) are reported, never raised.
"""
import json
import sys
import traceback

sys.path.insert(0, sys.argv[1])
import check_certificates as cc  # noqa: E402
import refsolve as rs  # noqa: E402


def q(x):
    return rs.q2s(x)


def run(job):
    op = job["op"]
    if op == "check":
        errs = cc.check(job["inst"], job["out"])
        return {"ok": not errs, "errors": errs}
    if op == "lp_solve":
        r = rs.lp_solve(job["A"], job["b"], job["c"])
        out = {"ok": True, "status": r["status"]}
        if r["status"] == "optimal":
            out["value"] = q(r["value"])
        if r["status"] == "infeasible":
            out["support"] = r["support"]
        out["rank"] = r["rank"]
        return out
    if op == "game_solve":
        work, v, omax, omin = rs.game_solve(job["g"])
        return {"ok": True, "values": [q(x) for x in v], "n_opt_max": len(omax), "n_opt_min": len(omin)}
    if op == "tropical_solve":
        A = [[rs.s2q(s) for s in row] for row in job["A"]]
        B = [[rs.s2q(s) for s in row] for row in job["B"]]
        finite, x, certs, v = rs.tropical_solve(A, B)
        return {"ok": True, "finite": finite, "x": [q(t) for t in x]}
    return {"ok": False, "errors": ["unknown op " + op]}


def main():
    with open(sys.argv[2]) as f, open(sys.argv[3], "w") as g:
        for line in f:
            job = json.loads(line)
            try:
                res = run(job)
            except Exception as e:  # report, never raise
                res = {"ok": False, "exception": f"{type(e).__name__}: {e}", "trace": traceback.format_exc()[-800:]}
            res["id"] = job["id"]
            g.write(json.dumps(res) + "\n")


main()
