# Audit (splp/audit-games): hand-made mutants of the game layer's certificate checkers (kvasir/game_cert.go:
# CheckSettlement and checkLoss; kvasir/game_quant.go: CheckReach, CheckMeanPayoff). Each mutant is applied in the
# worktree WT, the kill suite run (RUN, default the authors' checker tests plus kvasir/audit_cert_test.go's forged
# certificates, AUDIT_QUICK), the file restored. Usage: WT=<worktree> python3 scripts/audit_games_mutants.py [M1 M2 ...]
import subprocess, sys, os
# a scratch worktree of this repository (the mutants are written there, then restored)
WT = os.environ.get('WT') or sys.exit('set WT to a git worktree of this repository')
C = 'kvasir/game_cert.go'; Q = 'kvasir/game_quant.go'
M = [
 ('M1 win region leak unchecked', C, 'if !s.Win[v] {\n\t\t\treturn fmt.Errorf("certificate: the strategy leaves', 'if false {\n\t\t\treturn fmt.Errorf("certificate: the strategy leaves'),
 ('M2 bad reach unchecked', C, 'if s.Safe && a.V[v].Bad {\n\t\t\treturn fmt.Errorf("certificate: the strategy reaches', 'if false {\n\t\t\treturn fmt.Errorf("certificate: the strategy reaches'),
 ('M3 strongfair rest-reach unchecked', C, 'if reach[v] && !can[v] {', 'if false {'),
 ('M4 multi-vertex cycles ignored', C, 'cyclic := len(comp) > 1\n\t\t\tvar met', 'cyclic := false\n\t\t\tvar met'),
 ('M5 adversarial as busfair', C, 'if s.Fair == Adversarial || met&all == all {', 'if met&all == all {'),
 ('M6 self-loops ignored', C, '\t\t\t\t\t\tcyclic = cyclic || e.To == v\n\t\t\t\t\t\tmet |= e.Answers', '\t\t\t\t\t\tmet |= e.Answers'),
 ('M7 strategy graph empty', C, 'return a.Out[v][s.Strategy[v] : s.Strategy[v]+1]\n\t\t}\n\t\treturn a.Out[v]\n\t}\n\tfor v := range n {\n\t\tif len(a.Out[v]) == 0', 'return nil\n\t\t}\n\t\treturn a.Out[v]\n\t}\n\tfor v := range n {\n\t\tif len(a.Out[v]) == 0'),
 ('M8 met counts not-pending everywhere', C, 'met |= ^a.Pending[v]\n\t\t\t\tfor _, e := range next(v) {\n\t\t\t\t\tif member[e.To] {\n\t\t\t\t\t\tcyclic', 'met |= ^uint64(0)\n\t\t\t\tfor _, e := range next(v) {\n\t\t\t\t\tif member[e.To] {\n\t\t\t\t\t\tcyclic'),
 ('M9 removed winning unchecked', C, 'if c.Removed[v] <= n {', 'if false {'),
 ('M10 strongfair max never in F', C, 'inF = someX\n', 'inF = false\n'),
 ('M11 strongfair settled clause dropped', C, 'inF = settled(v) && allY || allY && someX', 'inF = allY && someX'),
 ('M12 strongfair X = Y_{i+2}', C, 'someX = someX || in(e.To, i+1)', 'someX = someX || in(e.To, i+2)'),
 ('M13 bad removal unchecked', C, 'if !s.Safe || !a.V[v].Bad {\n\t\t\t\t\treturn fmt.Errorf("certificate: vertex %d removed as bad"', 'if false {\n\t\t\t\t\treturn fmt.Errorf("certificate: vertex %d removed as bad"'),
 ('M14 losing in no layer allowed', C, 'if j < 0 {\n\t\t\treturn fmt.Errorf("certificate: losing vertex %d in no layer"', 'if false {\n\t\t\treturn fmt.Errorf("certificate: losing vertex %d in no layer"'),
 ('M15 layer0 core not bad allowed', C, 'if !s.Safe || !a.V[v].Bad {\n\t\t\t\treturn fmt.Errorf("certificate: vertex %d in layer 0', 'if false {\n\t\t\t\treturn fmt.Errorf("certificate: vertex %d in layer 0'),
 ('M16 attractor rank>=1 dropped', C, 'if r < 1 || !holds(func(_ int, e GameEdge) bool {\n\t\t\t\tu := e.To\n\t\t\t\treturn lower(u) || c.Layer[u] == j', 'if !holds(func(_ int, e GameEdge) bool {\n\t\t\t\tu := e.To\n\t\t\t\treturn lower(u) || c.Layer[u] == j'),
 ('M17 attractor rank <=', C, 'c.Rank[u] < r', 'c.Rank[u] <= r'),
 ('M18 core at rest allowed', C, 'if settled(v) {\n\t\t\t\treturn fmt.Errorf("certificate: core vertex %d is at rest"', 'if false {\n\t\t\t\treturn fmt.Errorf("certificate: core vertex %d is at rest"'),
 ('M19 core stays unchecked', C, 'if !holds(func(_ int, e GameEdge) bool { return stays(e.To) }) {', 'if false {'),
 ('M20 obligation rank <=', C, 'c.ObRank[ob][u] < r', 'c.ObRank[ob][u] <= r'),
 ('M21 holds vacuous for env', C, '\t\t\treturn !env\n\t\t}', '\t\t\treturn true\n\t\t}'),
 ('M22 every vertex existential', C, 'env := a.V[v].Owner != Max', 'env := true'),
 ('M23 same layer counts lower', C, 'return c.Layer[u] >= 0 && c.Layer[u] < j }', 'return c.Layer[u] >= 0 && c.Layer[u] <= j }'),
 ('M24 reach max lower bound dropped', Q, 'if x.Cmp(val(s)) > 0 { // lower', 'if false && x.Cmp(val(s)) > 0 { // lower'),
 ('M25 reach max upper bound dropped', Q, 'if x.Cmp(val(e.To)) < 0 {\n\t\t\t\t\treturn fmt.Errorf("max vertex', 'if false && x.Cmp(val(e.To)) < 0 {\n\t\t\t\t\treturn fmt.Errorf("max vertex'),
 ('M26 reach min upper bound dropped', Q, 'if x.Cmp(val(e.To)) > 0 {\n\t\t\t\t\treturn fmt.Errorf("min vertex', 'if false && x.Cmp(val(e.To)) > 0 {\n\t\t\t\t\treturn fmt.Errorf("min vertex'),
 ('M27 reach min strategy bound dropped', Q, 'if x.Cmp(val(s)) < 0 {\n\t\t\t\treturn fmt.Errorf("min vertex %d: below', 'if false && x.Cmp(val(s)) < 0 {\n\t\t\t\treturn fmt.Errorf("min vertex %d: below'),
 ('M28 reach prob sum unchecked', Q, 'if p.Cmp(one) != 0 || sum.Cmp(x) != 0 {', 'if sum.Cmp(x) != 0 {'),
 ('M29 reach random only <=', Q, 'if p.Cmp(one) != 0 || sum.Cmp(x) != 0 {', 'if p.Cmp(one) != 0 || sum.Cmp(x) < 0 {'),
 ('M30 progress min some edge', Q, 'ok = !slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return !in[e.To] })', 'ok = slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return in[e.To] })'),
 ('M31 progress max any edge', Q, 'ok = in[o.StrategyMax[v]]', 'ok = slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return in[e.To] })'),
 ('M32 target value unchecked', Q, 'if x.Cmp(one) != 0 {\n\t\t\t\treturn fmt.Errorf("target', 'if false {\n\t\t\t\treturn fmt.Errorf("target'),
 ('M33 negative values allowed', Q, 'if x == nil || x.Cmp(zero) < 0 || x.Cmp(one) > 0 {', 'if x == nil || false && x.Cmp(zero) < 0 || x.Cmp(one) > 0 {'),
 ('M34 mp low bound dropped', Q, 'if low[v].Cmp(o.Values[v]) < 0 {', 'if false {'),
 ('M35 mp high bound dropped', Q, 'if high[v].Cmp(o.Values[v]) > 0 {', 'if false {'),
 ('M36 mp no propagation', Q, 'if j := comp[e.To]; j != i && better(best[j], best[i]) {', 'if j := comp[e.To]; false && j != i && better(best[j], best[i]) {'),
 ('M37 karp min over j', Q, 'if wd == 0 || cmpFrac(mn, md, wn, wd) > 0 {', 'if wd == 0 || cmpFrac(mn, md, wn, wd) < 0 {'),
 ('M38 progress positivity skipped', Q, 'if val(v).Sign() > 0 && !in[v] {', 'if false {'),
]
RUN = os.environ.get('RUN') or 'TestSettlementAgainstBruteForce|TestTheCertificateCheckerSeesPlantedMistakes|TestReachSolversAgreeAndCertify|TestMeanPayoffSolversAgreeAndCertify|TestAuditForged|TestAuditReachMaxLowerBoundIsNeeded'
only = sys.argv[1:]
for name, f, old, new in M:
    if only and name.split()[0] not in only: continue
    p = os.path.join(WT, f)
    src = open(p).read()
    if src.count(old) != 1:
        print(f'{name}: SKIP (pattern count {src.count(old)})', flush=True); continue
    open(p, 'w').write(src.replace(old, new))
    try:
        r = subprocess.run(['nice','-n','10','go','test','./kvasir','-count=1','-run',RUN,'-timeout','900s'], cwd=WT,
            env={**os.environ, 'GOMAXPROCS':'4', 'AUDIT_QUICK':'1'}, capture_output=True, text=True)
        out = r.stdout + r.stderr
        if r.returncode == 0:
            print(f'{name}: SURVIVED', flush=True)
        else:
            killer = [l for l in out.splitlines() if l.startswith('--- FAIL') or 'panic:' in l or 'build failed' in l][:2]
            print(f'{name}: killed by {killer}', flush=True)
    finally:
        open(p, 'w').write(src)

# Results (fec056f + audit tests, 2026-11-28): 38 mutants. Against the authors' checker tests alone, 26 survive: M1-M6,
# M9-M24, M28, M31, M33, M35. With kvasir/audit_cert_test.go, 4 survive, each removing a redundant check: M1 (a strategy
# edge out of Win reaches a vertex whose loss the cycle/rest checks and the loss certificate already refute), M9
# (Removed of a winning vertex is never read: in() tests Win first), M16 (ranks only need to decrease strictly along
# edges of a finite graph), M28 (probabilities are validated when the arena is built, not part of the outcome).
# Rerun (splp/kvasir-games-fixes, after the audit fixes and the merge of splp/game-lp-fixes, 2026-11-29, under a 12G
# cap, peak 0.5 GB): the same 4 survive (M1, M9, M16, M28). M24 survived the earlier suite, which left out
# TestAuditReachMaxLowerBoundIsNeeded, the test pinning it; that test is now in RUN and kills it.
