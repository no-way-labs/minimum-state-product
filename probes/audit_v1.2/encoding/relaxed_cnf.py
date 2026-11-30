#!/usr/bin/env python3
"""An independent CNF for the relaxed convention (properties (1) to (5),
central daemon, no connectedness), and its answers on the six classes of
n = 5 state vectors with product below 96.

This file shares no code with probes/satlab/sat_valid_system.py and none
with the z3 script docs/m5rel/smt_relaxed_n5_n6.py.

Formula.  Variables: one-hot rule outputs; a marker g(c) for each
configuration; a rank rk(c) of B bits; for each site q a rank fq(q, c) of B
bits; auxiliary variables.  B = ceil(log2 product).  Clauses:
  liveness    every configuration has a privileged site;
  exclusion   a marked configuration has at most one privileged site;
  closure     a move from a marked configuration leads to a marked one;
  convergence a move between two unmarked configurations decreases rk
              (no closed walk through an unmarked configuration);
  fairness    for each site q, a move from a marked configuration made by a
              site other than q decreases fq(q, .) (every cycle inside the
              marked set contains a move of q);
  base        0^n is marked, the root site moves there to the value 1, and no
              other site is privileged there;
  predecessor every marked configuration has a marked predecessor.
The last two families lose no relaxed-valid system: the set of all
configurations on directed cycles is an admissible good set in which every
configuration has a predecessor; the root moves at some configuration of a
good cycle by fairness; a relabelling of the states of each site sends that
configuration to 0^n and the new value of the root to 1.

Controls: (2,2,2), (2,2,2,2) and (2,2,2,3) are satisfiable, and so is
(2,2,2,3,4); each model is classified by common.classify.

Usage (kissat on PATH):
  python3 probes/audit_v1.2/encoding/relaxed_cnf.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402

LIMIT = 840


def build_relaxed(ms, path, root):
    n = len(ms)
    cfgs = C.all_configs(ms)
    idx = {c: k for k, c in enumerate(cfgs)}
    P = len(cfgs)
    B = C.full_bits(ms)
    nv = [0]
    cl = []

    def new():
        nv[0] += 1
        return nv[0]

    Rv = {}
    for i in range(n):
        for a in range(ms[i - 1]):
            for x in range(ms[i]):
                for b in range(ms[(i + 1) % n]):
                    vs = [new() for _ in range(ms[i])]
                    for y, v in enumerate(vs):
                        Rv[(i, a, x, b, y)] = v
                    cl.append(vs)
                    for p in range(len(vs)):
                        for q in range(p + 1, len(vs)):
                            cl.append([-vs[p], -vs[q]])
    g = [new() for _ in range(P)]
    rk = [[new() for _ in range(B)] for _ in range(P)]
    fq = [[[new() for _ in range(B)] for _ in range(P)] for _ in range(n)]

    def greater(guard, X, Y):
        """guard implies X > Y (bit 0 most significant)."""
        prev = guard
        for k in range(B):
            cl.append([-prev, X[k], -Y[k]])
            if k == B - 1:
                cl.append([-prev, X[k]])
                cl.append([-prev, -Y[k]])
            else:
                nx = new()
                cl.append([-prev, X[k], Y[k], nx])
                cl.append([-prev, -X[k], -Y[k], nx])
                prev = nx

    zero = idx[(0,) * n]
    cl.append([g[zero]])
    cl.append([Rv[(root, 0, 0, 0, 1)]])
    for i in range(n):
        if i != root:
            cl.append([Rv[(i, 0, 0, 0, 0)]])
    preds = [[] for _ in range(P)]
    for c in cfgs:
        ci = idx[c]
        stay = [Rv[(i, c[i - 1], c[i], c[(i + 1) % n], c[i])] for i in range(n)]
        cl.append([-s for s in stay])
        for i in range(n):
            for j in range(i + 1, n):
                cl.append([-g[ci], stay[i], stay[j]])
        for i in range(n):
            a, x, b = c[i - 1], c[i], c[(i + 1) % n]
            for y in range(ms[i]):
                if y == x:
                    continue
                e = Rv[(i, a, x, b, y)]
                d = idx[c[:i] + (y,) + c[i + 1:]]
                cl.append([-g[ci], -e, g[d]])
                t = new()
                cl.append([g[ci], -e, g[d], t])
                greater(t, rk[ci], rk[d])
                u = new()
                cl.append([-g[ci], -e, u])
                for q in range(n):
                    if q != i:
                        greater(u, fq[q][ci], fq[q][d])
                pe = new()
                cl.append([-pe, g[ci]])
                cl.append([-pe, e])
                preds[d].append(pe)
    for k in range(P):
        cl.append([-g[k]] + preds[k])
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (nv[0], len(cl)))
        f.write("".join(" ".join(map(str, c)) + " 0\n" for c in cl))
    return Rv, nv[0], len(cl)


def main():
    print("relaxed_cnf.py   kissat %s, python %s" % (C.solver_version("kissat"), sys.version.split()[0]))
    runs = [("control", (2, 2, 2)), ("control", (2, 2, 2, 2)), ("control", (2, 2, 2, 3)),
            ("below 96", (2, 2, 2, 2, 2)), ("below 96", (2, 2, 2, 2, 3)), ("below 96", (2, 2, 2, 2, 4)),
            ("below 96", (2, 2, 2, 3, 3)), ("below 96", (2, 2, 3, 2, 3)), ("below 96", (2, 2, 2, 2, 5)),
            ("control", (2, 2, 2, 3, 4))]
    with C.tmpdir() as tmp:
        for kind, ms in runs:
            root = max(range(len(ms)), key=lambda i: (ms[i], i))   # a site with the most states
            path = os.path.join(tmp, "rel_%s.cnf" % "_".join(map(str, ms)))
            Rv, nv, ncl = build_relaxed(ms, path, root)
            sha = C.sha256_file(path)[:16]
            st, model, dt = C.run_solver(path, LIMIT, "kissat")
            extra = ""
            if st == "SATISFIABLE":
                rules = {k[:4]: k[4] for k, v in Rv.items() if v in model}
                res = C.classify(ms, rules)
                extra = "  model: valid without connectedness=%s, with connectedness=%s, cycle lengths %s" % (
                    res["relaxed"], res["connected"], sorted(c["len"] for c in res["cycles"]))
            print("   %-9s %-10s product %-2d root %d vars %d clauses %d sha256[:16] %s  %s  %.1f s%s"
                  % (kind, ",".join(map(str, ms)), C.product(ms), root, nv, ncl, sha, st, dt, extra),
                  flush=True)
            os.remove(path)


if __name__ == "__main__":
    main()
