#!/usr/bin/env python3
"""valid2.py: second decision procedure for "the state vector m admits a
valid system", written from the definition (see defcheck.py), independent of
probes/satlab/sat_valid_system.py.

Method: a CNF formula solved with CaDiCaL.  Differences from the first
implementation: the acyclicity part is a transitive-closure relation (or a
unary rank), not a binary rank; the root is an existentially chosen
configuration, not a normalised one; the rule tables have no "stay" variable;
configurations are indexed with site 0 as the least significant digit.

Variables
  F[i,a,x,b,y]  (y != x)   f_i(a, x, b) = y.  At most one y per (i, a, x, b);
                           none true means f_i(a, x, b) = x (site idle).
  L[c]                     configuration c lies on the cycle.
  r[c]                     c is the root (exactly one root; a constant when
                           --root zero).
  T[s,v]  (s != v)         --acyc tc: v is reachable from s by a nonempty
                           path whose edges all end outside the root.
  U[c,k]  (1 <= k < P)     --acyc unary: rank(c) >= k.

Clauses, with "c -i-> d" for "site i fires at c and gives d"
  (S)  every configuration has a privileged site                (no sink)
  (R)  r[c] -> L[c]
  (X)  L[c] -> at most one site is privileged at c
  (C)  L[c] and c -i-> d  ->  L[d]
  (P)  L[d] -> some c -i-> d with L[c]
  (F)  for every site i, some c -i-> d with L[c]                 (fairness)
  (A)  the graph without the edges that end in the root is acyclic:
         tc:    c -> d, d not root          ->  T[c,d]
                T[s,c], c -> d, d not root  ->  T[s,d]   (false when d = s)
         unary: c -> d, d not root          ->  rank(c) > rank(d),
                ranks in 0 .. P-1

Soundness (model => valid system).  By (A) every directed cycle contains the
root.  By (R), (S), (X), (C) the set L contains the root, is closed under
edges, and each of its configurations has exactly one outgoing edge; by (P)
the successor map of L is onto, hence a permutation of L, so L is a union of
directed cycles.  Each of them contains the root, so L is one cycle, and a
cycle through the root must follow the unique outgoing edges, so it is the
only directed cycle of the graph.  (F) is fairness on it.

Completeness (valid system => model).  In a valid system a configuration c of
the cycle C has exactly one privileged site: a second edge c -> d' leads, as
there is no sink, to a cycle, which must be C, and returning to c along C
would give a second directed cycle.  Take L = C, any root in C, T = the
reachability relation of (A), or rank(c) = the largest number of edges of a
path from c in the graph without the edges that end in the root (it is at
most P - 1).

Choice of the root (--root)
  free  any configuration of the cycle.  No assumption.
  min   the configuration of the cycle with the least index.  No assumption:
        a nonempty set of configurations has a least element.
  zero  the configuration 0^n.  Assumes that some valid system for m has 0^n
        on its cycle if any valid system for m exists.  Justification:
        renaming the states of each site by a bijection is an isomorphism of
        configuration graphs that preserves which site fires on each edge;
        rename so that one chosen cycle configuration becomes 0^n.
  --pin (with --root zero): additionally site 0 fires at 0^n and moves to 1.
        Justification: by fairness site 0 fires at some cycle configuration;
        rename that configuration to 0^n and the new value of site 0 to 1.
        This is the normalisation of the first implementation and is used
        here only to compare the two on restricted instances.

Usage: valid2.py M [--root free|min|zero] [--acyc tc|unary] [--pin]
                   [--timeout SEC] [--cnf PATH] [--solver cadical] [--rules]
"""
import argparse
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import defcheck  # noqa: E402

TRUE = "TRUE"
FALSE = "FALSE"


def encode(m, root="min", acyc="tc", fixed=(), pin=False):
    """Returns (number of variables, clauses, F).  fixed is an iterable of
    (i, a, x, b, y) meaning f_i(a, x, b) = y."""
    m = tuple(m)
    n = len(m)
    if n < 3 or min(m) < 2:
        raise ValueError("need at least 3 sites with at least 2 states each")
    w = [1] * n
    for i in range(1, n):
        w[i] = w[i - 1] * m[i - 1]
    P = w[n - 1] * m[n - 1]
    dig = [[(c // w[i]) % m[i] for i in range(n)] for c in range(P)]
    clauses = []
    counter = [0]

    def new():
        counter[0] += 1
        return counter[0]

    def neg(lit):
        if lit is TRUE:
            return FALSE
        if lit is FALSE:
            return TRUE
        return -lit

    def emit(*lits):
        out = []
        for lit in lits:
            if lit is TRUE:
                return
            if lit is not FALSE:
                out.append(lit)
        clauses.append(out)

    # Rule tables.
    F = {}
    PR = {}
    for i in range(n):
        for a in range(m[(i - 1) % n]):
            for x in range(m[i]):
                for b in range(m[(i + 1) % n]):
                    vs = []
                    for y in range(m[i]):
                        if y != x:
                            F[(i, a, x, b, y)] = new()
                            vs.append(F[(i, a, x, b, y)])
                    for p in range(len(vs)):
                        for q in range(p + 1, len(vs)):
                            emit(-vs[p], -vs[q])
                    if len(vs) == 1:
                        PR[(i, a, x, b)] = vs[0]
                    else:
                        pv = new()
                        PR[(i, a, x, b)] = pv
                        for v in vs:
                            emit(-v, pv)
                        emit(-pv, *vs)

    priv = []
    moves = []
    for c in range(P):
        pc, mc = [], []
        for i in range(n):
            a, x, b = dig[c][(i - 1) % n], dig[c][i], dig[c][(i + 1) % n]
            pc.append(PR[(i, a, x, b)])
            for y in range(m[i]):
                if y != x:
                    mc.append((i, F[(i, a, x, b, y)], c + (y - x) * w[i]))
        priv.append(pc)
        moves.append(mc)

    L = [new() for _ in range(P)]
    if root in ("free", "min"):
        r = [new() for _ in range(P)]
        emit(*r)
        for c in range(P):
            for d in range(c + 1, P):
                emit(-r[c], -r[d])
        if root == "min":
            for c in range(P):
                for d in range(c):
                    emit(-r[c], -L[d])
    elif root == "zero":
        r = [TRUE if c == 0 else FALSE for c in range(P)]
    else:
        raise ValueError("root must be free, min or zero")

    inc = [[] for _ in range(P)]
    fire = [[] for _ in range(n)]
    for c in range(P):
        emit(*priv[c])                                      # (S)
        emit(neg(r[c]), L[c])                               # (R)
        for i in range(n):
            for j in range(i + 1, n):
                emit(-L[c], -priv[c][i], -priv[c][j])       # (X)
        for (i, e, d) in moves[c]:
            emit(-L[c], -e, L[d])                           # (C)
            aux = new()                                     # aux -> L[c], c -i-> d
            emit(-aux, L[c])
            emit(-aux, e)
            inc[d].append(aux)
            fire[i].append(aux)
    for d in range(P):
        emit(-L[d], *inc[d])                                # (P)
    for i in range(n):
        emit(*fire[i])                                      # (F)

    if acyc == "tc":                                        # (A)
        T = {}
        for s in range(P):
            for v in range(P):
                if s != v:
                    T[(s, v)] = new()
        for c in range(P):
            for (i, e, d) in moves[c]:
                emit(-e, r[d], T[(c, d)])
                for s in range(P):
                    if s == c:
                        continue
                    if s == d:
                        emit(-T[(s, c)], -e, r[d])
                    else:
                        emit(-T[(s, c)], -e, r[d], T[(s, d)])
    elif acyc == "unary":
        K = P - 1
        U = [[None] + [new() for _ in range(K)] for _ in range(P)]
        for c in range(P):
            for k in range(1, K):
                emit(-U[c][k + 1], U[c][k])
        for c in range(P):
            for (i, e, d) in moves[c]:
                emit(-e, r[d], U[c][1])
                for k in range(1, K):
                    emit(-e, r[d], -U[d][k], U[c][k + 1])
                emit(-e, r[d], -U[d][K])
    else:
        raise ValueError("acyc must be tc or unary")

    def force(i, a, x, b, y):
        if y == x:
            for yy in range(m[i]):
                if yy != x:
                    emit(-F[(i, a, x, b, yy)])
        else:
            emit(F[(i, a, x, b, y)])

    for (i, a, x, b, y) in fixed:
        force(i, a, x, b, y)
    if pin:
        if root != "zero":
            raise ValueError("--pin needs --root zero")
        force(0, 0, 0, 0, 1)
    return counter[0], clauses, F


def write_dimacs(path, nv, clauses):
    with open(path, "w") as out:
        out.write("p cnf %d %d\n" % (nv, len(clauses)))
        buf = []
        for cl in clauses:
            buf.append(" ".join(map(str, cl)) + " 0\n")
            if len(buf) >= 100000:
                out.write("".join(buf))
                buf = []
        out.write("".join(buf))


def run_solver(path, solver="cadical", timeout=0):
    base = os.path.basename(solver)
    cmd = [solver, "-q"]
    if timeout:
        cmd += (["-t", str(int(timeout))] if base.startswith("cadical")
                else ["--time=%d" % int(timeout)])
    cmd.append(path)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    status = "UNKNOWN"
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith("s "):
            status = {"SATISFIABLE": "SAT",
                      "UNSATISFIABLE": "UNSAT"}.get(line[2:].strip(), "UNKNOWN")
        elif line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    model.add(v)
    if (status == "SAT") != (p.returncode == 10) or \
            (status == "UNSAT") != (p.returncode == 20):
        raise RuntimeError("solver exit status %d does not match answer %s: %s"
                           % (p.returncode, status, p.stderr[-300:]))
    return status, model, dt


def decode(m, F, model):
    rules = {}
    for (i, a, x, b) in defcheck.neighbourhoods(m):
        ys = [y for y in range(m[i]) if y != x and F[(i, a, x, b, y)] in model]
        if len(ys) > 1:
            raise RuntimeError("model sets two outputs for one neighbourhood")
        rules[(i, a, x, b)] = ys[0] if ys else x
    return rules


def decide(m, root="min", acyc="tc", fixed=(), pin=False, timeout=0,
           cnf=None, keep=False, solver="cadical"):
    """Result dict; status is SAT, UNSAT or UNKNOWN (time limit).  Every SAT
    answer is checked against the definition with defcheck.check."""
    m = tuple(m)
    fixed = list(fixed)
    t0 = time.time()
    nv, clauses, F = encode(m, root, acyc, fixed, pin)
    if cnf is None:
        fd, cnf = tempfile.mkstemp(prefix="v2_%s_" % "_".join(map(str, m)),
                                   suffix=".cnf")
        os.close(fd)
    write_dimacs(cnf, nv, clauses)
    tb = time.time() - t0
    try:
        status, model, dt = run_solver(cnf, solver, timeout)
    finally:
        if not keep and os.path.exists(cnf):
            os.remove(cnf)
    res = {"m": list(m), "root": root, "acyc": acyc, "pin": pin,
           "vars": nv, "clauses": len(clauses), "build_s": round(tb, 2),
           "solve_s": round(dt, 2), "status": status}
    if status == "SAT":
        rules = decode(m, F, model)
        ok, msg, cycle = defcheck.check(m, rules)
        respects = all(rules[(i, a, x, b)] == y for (i, a, x, b, y) in fixed)
        res.update({"rules": rules, "valid": ok and respects, "message": msg,
                    "cycle_length": len(cycle) if cycle else 0,
                    "zero_on_cycle": bool(cycle) and tuple([0] * len(m)) in cycle})
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("m")
    ap.add_argument("--root", default="min", choices=["free", "min", "zero"])
    ap.add_argument("--acyc", default="tc", choices=["tc", "unary"])
    ap.add_argument("--pin", action="store_true")
    ap.add_argument("--timeout", type=int, default=0)
    ap.add_argument("--cnf", default=None)
    ap.add_argument("--solver", default="cadical")
    ap.add_argument("--rules", action="store_true")
    a = ap.parse_args()
    try:
        os.nice(10)
    except OSError:
        pass
    m = tuple(int(x) for x in a.m.split(","))
    res = decide(m, a.root, a.acyc, (), a.pin, a.timeout, a.cnf,
                 a.cnf is not None, a.solver)
    rules = res.pop("rules", None)
    print(res)
    if rules is not None and a.rules:
        print(defcheck.to_text(m, rules))
    return {"SAT": 10, "UNSAT": 20}.get(res["status"], 0)


if __name__ == "__main__":
    sys.exit(main())
