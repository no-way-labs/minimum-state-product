#!/usr/bin/env python3
"""SAT decision procedure for "ms admits a valid self-stabilizing token ring".

Model (paper2 connected convention = Lean `TokenRing.IsValidSelfStabilizingSystem`):
ring of n sites, site i has ms[i] states and a rule f_i(left, self, right).
A site is privileged when its rule changes its value.  Central daemon.

Fact used: a rule family is valid iff its configuration graph (edge = one
privileged site fires) has no sink and exactly one directed cycle, and that
cycle is fair.  (Convergence + closure + mutual exclusion on the cycle say the
same thing.)

Encoding (sound and complete when B >= ceil(log2(prod ms))):
  R[i,a,x,b,y]   one-hot rule output
  g[c]           c is marked good; g[0^n] holds (WLOG by per-site relabelling)
  rk[c]          B-bit rank; every edge c -> c' with c' != 0^n has rk[c] > rk[c']
  liveness       every config has a privileged site
  closure        g[c] and edge c -> c' imply g[c']
  exclusion      g[c] implies at most one privileged site
  root           at 0^n exactly `root_site` is privileged and moves to value 1
                 (WLOG: some cycle config has root_site privileged, by fairness)
  cycle          every good config has a good predecessor, so g is exactly
                 the unique cycle (rank forces every cycle through 0^n)
  fairness       every site is the mover of some good config
Every model is re-checked by an independent graph verifier.

Usage: sat_valid_system.py "2,2,2,4" [--bits B] [--root S] [--timeout SEC]
                           [--cnf PATH] [--keep]
"""
import argparse
import itertools
import os
import subprocess
import sys
import time


def cfg_index(ms):
    n = len(ms)
    mult = [1] * n
    for i in range(n - 2, -1, -1):
        mult[i] = mult[i + 1] * ms[i + 1]
    return mult


# Optional fixed rule entries {(site, left, self, right): output}; each becomes
# a unit clause.  Used to test structural hypotheses (for example copy sites).
EXTRA_RULES = {}

# Optional base configuration that plays the role of 0^n (marked good, the
# root site is privileged there and moves to value 1).  None means 0^n.
BASE = None

# Optional groups of sites forced to share one rule table, entry for entry.
# Sites in a group need equal (left, self, right) alphabet sizes.
TIES = []


def copy_rules(ms, sites, side):
    """Rule entries making each listed site copy its left ('l') or right ('r')
    neighbour whenever it differs from it.  Needs equal alphabet sizes."""
    n = len(ms)
    out = {}
    for i in sites:
        src = (i - 1) % n if side == "l" else (i + 1) % n
        assert ms[src] == ms[i], "copy site needs a same-size neighbour"
        for a in range(ms[(i - 1) % n]):
            for x in range(ms[i]):
                for b in range(ms[(i + 1) % n]):
                    out[(i, a, x, b)] = a if side == "l" else b
    return out


def build_cnf(ms, B, root_site, path):
    n = len(ms)
    P = 1
    for m in ms:
        P *= m
    mult = cfg_index(ms)
    nv = 0
    R = {}
    ncl = 0
    body = path + ".body"
    out = open(body, "w")
    buf = []

    def emit(cl):
        nonlocal ncl
        ncl += 1
        buf.append(" ".join(map(str, cl)) + " 0\n")
        if len(buf) >= 200000:
            out.write("".join(buf))
            buf.clear()

    for i in range(n):
        ml, mr = ms[(i - 1) % n], ms[(i + 1) % n]
        for a in range(ml):
            for x in range(ms[i]):
                for b in range(mr):
                    vs = []
                    for y in range(ms[i]):
                        nv += 1
                        R[(i, a, x, b, y)] = nv
                        vs.append(nv)
                    emit(vs)
                    for p in range(len(vs)):
                        for q in range(p + 1, len(vs)):
                            emit([-vs[p], -vs[q]])
    g0 = nv + 1
    nv += P
    rk0 = nv + 1
    nv += P * B

    def g(c):
        return g0 + c

    def rk(c, k):
        return rk0 + c * B + k

    preds = [[] for _ in range(P)]
    fair = [[] for _ in range(n)]
    base = tuple(BASE) if BASE is not None else tuple([0] * n)
    assert base[root_site] == 0
    bidx = sum(base[i] * mult[i] for i in range(n))
    emit([g(bidx)])
    for grp in TIES:
        i0 = grp[0]
        for j in grp[1:]:
            assert (ms[i0 - 1], ms[i0], ms[(i0 + 1) % n]) == (
                ms[j - 1], ms[j], ms[(j + 1) % n])
            for (fi, fa, fx, fb, fy), v in list(R.items()):
                if fi == i0:
                    emit([-v, R[(j, fa, fx, fb, fy)]])
    for (fi, fa, fx, fb), fy in EXTRA_RULES.items():
        emit([R[(fi, fa, fx, fb, fy)]])
    for i in range(n):
        tl, tx, tr = base[i - 1], base[i], base[(i + 1) % n]
        if i == root_site:
            emit([R[(i, tl, tx, tr, 1)]])
        else:
            emit([R[(i, tl, tx, tr, tx)]])

    for c in itertools.product(*[range(m) for m in ms]):
        ci = sum(c[i] * mult[i] for i in range(n))
        stay = [R[(i, c[i - 1], c[i], c[(i + 1) % n], c[i])] for i in range(n)]
        emit([-s for s in stay])
        gc = g(ci)
        for i in range(n):
            for j in range(i + 1, n):
                emit([-gc, stay[i], stay[j]])
        for i in range(n):
            a, x, b = c[i - 1], c[i], c[(i + 1) % n]
            for y in range(ms[i]):
                if y == x:
                    continue
                e = R[(i, a, x, b, y)]
                di = ci + (y - x) * mult[i]
                emit([-gc, -e, g(di)])
                nv += 1
                pe = nv
                emit([-pe, gc])
                emit([-pe, e])
                preds[di].append(pe)
                fair[i].append(pe)
                if di == bidx:
                    continue
                prev = e
                for k in range(B):
                    ak, bk = rk(ci, k), rk(di, k)
                    emit([-prev, ak, -bk])
                    if k == B - 1:
                        emit([-prev, ak, bk])
                        emit([-prev, -ak, -bk])
                    else:
                        nv += 1
                        eq = nv
                        emit([-prev, ak, bk, eq])
                        emit([-prev, -ak, -bk, eq])
                        prev = eq
    for c in range(P):
        emit([-g(c)] + preds[c])
    for i in range(n):
        emit(fair[i])
    out.write("".join(buf))
    out.close()
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (nv, ncl))
        with open(body) as bf:
            while True:
                chunk = bf.read(1 << 24)
                if not chunk:
                    break
                f.write(chunk)
    os.remove(body)
    return R, nv, ncl


def run_solver(path, timeout, solver):
    base = os.path.basename(solver)
    if base == "pysat":
        from pysat.formula import CNF
        from pysat.solvers import Solver
        t0 = time.time()
        with Solver(name="cadical195", bootstrap_with=CNF(from_file=path)) as s:
            ok = s.solve()
            model = set(v for v in (s.get_model() or []) if v > 0)
        return ("SATISFIABLE" if ok else "UNSATISFIABLE"), model, time.time() - t0
    if base.startswith("kissat"):
        cmd = [solver, "-q"] + (["--time=%d" % timeout] if timeout else [])
    elif base.startswith("cadical"):
        cmd = [solver, "-q"] + (["-t", str(timeout)] if timeout else [])
    else:
        cmd = [solver] + (["-T:%d" % timeout] if timeout else [])
    cmd += os.environ.get("SAT_ARGS", "").split()
    cmd.append(path)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    status = "UNKNOWN"
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    model.add(v)
    if status == "UNKNOWN" and "timeout" in (p.stdout + p.stderr).lower():
        status = "TIMEOUT"
    return status, model, dt


def decode_rules(ms, R, model):
    rules = {}
    for (i, a, x, b, y), v in R.items():
        if v in model:
            rules[(i, a, x, b)] = y
    return rules


def verify(ms, rules):
    """Independent check.  Returns (ok, message, cycle_length)."""
    n = len(ms)
    mult = cfg_index(ms)
    configs = list(itertools.product(*[range(m) for m in ms]))
    P = len(configs)
    succ = []
    for ci, c in enumerate(configs):
        s = []
        for i in range(n):
            y = rules[(i, c[i - 1], c[i], c[(i + 1) % n])]
            if y != c[i]:
                s.append((i, ci + (y - c[i]) * mult[i]))
        if not s:
            return False, "sink at %s" % (c,), 0
        succ.append(s)
    # Kahn peel on reversed sense: repeatedly remove configs with no
    # remaining successors is impossible (no sinks); instead peel configs
    # with indegree 0, the remainder is the union of all cycles and the
    # paths between them.
    indeg = [0] * P
    for s in succ:
        for _, d in s:
            indeg[d] += 1
    alive = [True] * P
    stack = [c for c in range(P) if indeg[c] == 0]
    while stack:
        c = stack.pop()
        alive[c] = False
        for _, d in succ[c]:
            indeg[d] -= 1
            if indeg[d] == 0:
                stack.append(d)
    core = [c for c in range(P) if alive[c]]
    if not core:
        return False, "no cycle", 0
    # The core must be one simple cycle on which every config has exactly
    # one privileged site.
    movers = set()
    start = core[0]
    seen = set()
    c = start
    while c not in seen:
        seen.add(c)
        if len(succ[c]) != 1:
            return False, "core config %s has %d privileged sites" % (
                configs[c], len(succ[c])), 0
        movers.add(succ[c][0][0])
        c = succ[c][0][1]
    if c != start or len(seen) != len(core):
        return False, "core is not a single cycle (core=%d, walk=%d)" % (
            len(core), len(seen)), 0
    if len(movers) != n:
        return False, "unfair: movers %s" % sorted(movers), len(core)
    return True, "valid", len(core)


def decide(ms, B=None, root_site=0, timeout=0, cnf=None, keep=False,
           solver="kissat"):
    P = 1
    for m in ms:
        P *= m
    full = max(1, (P - 1).bit_length())
    if B is None:
        B = full
    if cnf is None:
        cnf = os.path.join(os.environ.get("TMPDIR", "."),
                           "vs_%s_b%d_r%d_p%d.cnf" % ("_".join(map(str, ms)), B,
                                                  root_site, os.getpid()))
    t0 = time.time()
    R, nv, ncl = build_cnf(ms, B, root_site, cnf)
    tb = time.time() - t0
    status, model, dt = run_solver(cnf, timeout, solver)
    res = {"ms": list(ms), "bits": B, "complete": B >= full, "root": root_site,
           "vars": nv, "clauses": ncl, "build_s": round(tb, 1),
           "solve_s": round(dt, 1), "status": status}
    if status.startswith("SAT"):
        rules = decode_rules(ms, R, model)
        ok, msg, L = verify(ms, rules)
        res.update({"verified": ok, "verify_msg": msg, "cycle_length": L,
                    "rules": {",".join(map(str, k)): v
                              for k, v in sorted(rules.items())}})
    if not keep and os.path.exists(cnf):
        os.remove(cnf)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ms")
    ap.add_argument("--bits", type=int, default=None)
    ap.add_argument("--root", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=0)
    ap.add_argument("--cnf", default=None)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--rules", action="store_true")
    ap.add_argument("--copy-left", default="")
    ap.add_argument("--copy-right", default="")
    a = ap.parse_args()
    ms = tuple(int(x) for x in a.ms.split(","))
    if a.copy_left:
        EXTRA_RULES.update(copy_rules(ms, [int(x) for x in a.copy_left.split(",")], "l"))
    if a.copy_right:
        EXTRA_RULES.update(copy_rules(ms, [int(x) for x in a.copy_right.split(",")], "r"))
    res = decide(ms, a.bits, a.root, a.timeout, a.cnf, a.keep, a.solver)
    rules = res.pop("rules", None)
    print(res)
    if a.rules and rules:
        print(rules)


if __name__ == "__main__":
    main()
