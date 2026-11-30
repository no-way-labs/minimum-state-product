#!/usr/bin/env python3
"""Tests of the CNF built by probes/satlab/sat_valid_system.py::build_cnf.

part n3     On (2,2,2), for each rank width B in (3, 2, 1) and each root
            site, all models of the CNF are enumerated (projected on the rule
            variables, with blocking clauses) and the set of rule families is
            compared with the brute-force list n3_valid.txt written by
            n3_bruteforce.c: the families that are valid, have 000 on their
            cycle and have the root as the mover at 000.  Expected: equality
            at B = 3 = ceil(log2 8); a subset for B < 3.

part fixed  Instances in which every rule variable is fixed by a unit clause.
            The CNF must then be satisfiable if and only if the rule family
            is valid, 0^n is on its cycle, and the root is the mover at 0^n
            and moves to the value 1.  The right-hand side is decided by
            common.classify, which shares no code with the encoder.
            Systems: two stored witnesses and seven models returned by
            sat_valid_system.decide.  For each: relabelled copies with the
            root at the mover (expected SAT), the same with a wrong root
            (expected UNSAT), one-entry mutations (either), and bad
            configurations with one privileged site moved to 0^n (expected
            UNSAT).  Rotation and reflection of each system are checked to
            keep validity.

Usage (kissat on PATH; run n3_bruteforce first):
  python3 probes/audit_v1.2/encoding/encoding_tests.py n3 fixed
"""
import os
import random
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402

sys.path.insert(0, C.SATLAB)
import sat_valid_system as S  # noqa: E402  (object under test)

random.seed(20261129)
TMP = None


def cnf_body(ms, B, root, extra=None):
    S.EXTRA_RULES = dict(extra or {})
    S.BASE = None
    S.TIES = []
    path = os.path.join(TMP, "enc.cnf")
    Rv, nv, ncl = S.build_cnf(ms, B, root, path)
    with open(path) as f:
        f.readline()
        body = f.read()
    os.remove(path)
    S.EXTRA_RULES = {}
    return Rv, nv, ncl, body


def solve_body(nv, ncl, body, extra_clauses=()):
    path = os.path.join(TMP, "run.cnf")
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (nv, ncl + len(extra_clauses)))
        f.write(body)
        for cl in extra_clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    st, model, _ = C.run_solver(path)
    return st, model


def part_n3():
    fam = {}
    for line in open(os.path.join(HERE, "n3_valid.txt")):
        F, mask, priv0 = map(int, line.split())
        fam[F] = (mask, priv0)
    print("[n3] valid rule families on (2,2,2) in n3_valid.txt:", len(fam))
    ms = (2, 2, 2)

    def family_of(Rv, model):
        F = 0
        for i in range(3):
            for a in range(2):
                for x in range(2):
                    for b in range(2):
                        if Rv[(i, a, x, b, 1 - x)] in model:
                            F |= 1 << (8 * i + a * 4 + x * 2 + b)
        return F

    for B in (3, 2, 1):
        for root in range(3):
            Rv, nv, ncl, body = cnf_body(ms, B, root)
            found, blocks = set(), []
            while True:
                st, model = solve_body(nv, ncl, body, blocks)
                if st != "SATISFIABLE":
                    assert st == "UNSATISFIABLE", st
                    break
                F = family_of(Rv, model)
                assert F not in found
                found.add(F)
                blocks.append([-v for v in Rv.values() if v in model])
            expect = {F for F, (mask, priv0) in fam.items() if (mask & 1) and priv0 == (1 << root)}
            print("[n3] B=%d root=%d: rule families with a model %d; brute-force families (valid, 000 on "
                  "the cycle, root moves at 000) %d; equal=%s; subset=%s"
                  % (B, root, len(found), len(expect), found == expect, found <= expect))


def expected_accept(ms, rules, root):
    res = C.classify(ms, rules)
    if not res["connected"]:
        return False
    zero = (0,) * len(ms)
    if zero not in set(res["cycles"][0]["configs"]):
        return False
    return C.privileged(ms, rules, zero) == [(root, 1)]


def cnf_accepts(ms, rules, root):
    Rv, nv, ncl, body = cnf_body(ms, C.full_bits(ms), root, extra=rules)
    st, model = solve_body(nv, ncl, body)
    assert st in ("SATISFIABLE", "UNSATISFIABLE"), st
    return st == "SATISFIABLE"


def sig_for(ms, cstar, mover, newval):
    """Per-site permutations sending cstar to 0^n and newval to 1 at the mover."""
    sig = []
    for j, m in enumerate(ms):
        perm = [None] * m
        perm[cstar[j]] = 0
        free = list(range(1, m))
        if j == mover:
            perm[newval] = 1
            free.remove(1)
        random.shuffle(free)
        for a in range(m):
            if perm[a] is None:
                perm[a] = free.pop()
        sig.append(perm)
    return sig


def part_fixed():
    systems = []
    for name in ("n4opt", "n5"):
        ms, rules = C.load_stored_witness(name)
        systems.append(("stored witness_%s" % name, ms, rules))
    for ms in ((2, 2, 3), (2, 3, 3), (3, 3, 3), (3, 2, 4), (2, 2, 2, 3), (2, 3, 2, 3), (2, 2, 2, 4)):
        r = S.decide(ms, None, 0, 0, os.path.join(TMP, "d.cnf"), False, "kissat")
        print("[fixed] decide", ms, r["status"], "verified", r.get("verified"), "cycle length",
              r.get("cycle_length"))
        if r["status"].startswith("SAT"):
            rules = {tuple(int(t) for t in k.split(",")): v for k, v in r["rules"].items()}
            systems.append(("decide model on %s" % (ms,), ms, rules))
    tally = Counter()
    mism = []
    for name, ms, rules in systems:
        n = len(ms)
        res = C.classify(ms, rules)
        assert res["connected"], name
        ms_r, rules_r = C.reflect(ms, rules)
        ms_t, rules_t = C.rotate(ms, rules, 1)
        ok_sym = C.classify(ms_r, rules_r)["connected"] and C.classify(ms_t, rules_t)["connected"]
        tally[("reflection and rotation by one site keep validity", ok_sym)] += 1
        cyc = C.walk_cycle(ms, rules, res["cycles"][0]["configs"][0])
        cycset = {c for c, i, y in cyc}
        for (cstar, mover, newval) in random.sample(cyc, min(5, len(cyc))):
            rules2 = C.relabel(ms, rules, sig_for(ms, cstar, mover, newval))
            exp = expected_accept(ms, rules2, mover)
            got = cnf_accepts(ms, rules2, mover)
            tally[("relabelled valid system, root = mover", "expected %s" % exp, "CNF %s" % got)] += 1
            if exp != got or not exp:
                mism.append((name, "relabelled", cstar, mover))
            other = (mover + 1) % n
            exp, got = expected_accept(ms, rules2, other), cnf_accepts(ms, rules2, other)
            tally[("same system, wrong root", "expected %s" % exp, "CNF %s" % got)] += 1
            if exp != got:
                mism.append((name, "wrong root", cstar, mover))
            keys = sorted(rules2)
            for _ in range(6):
                k = random.choice(keys)
                if k[1:] == (0, 0, 0):
                    continue
                r3 = dict(rules2)
                r3[k] = random.choice([v for v in range(ms[k[0]]) if v != rules2[k]])
                exp, got = expected_accept(ms, r3, mover), cnf_accepts(ms, r3, mover)
                tally[("one-entry mutation", "expected %s" % exp, "CNF %s" % got)] += 1
                if exp != got:
                    mism.append((name, "mutation", k))
        single_bad = [c for c in C.all_configs(ms)
                      if c not in cycset and len(C.privileged(ms, rules, c)) == 1]
        for cstar in random.sample(single_bad, min(4, len(single_bad))):
            (mover, newval), = C.privileged(ms, rules, cstar)
            rules2 = C.relabel(ms, rules, sig_for(ms, cstar, mover, newval))
            exp, got = expected_accept(ms, rules2, mover), cnf_accepts(ms, rules2, mover)
            tally[("bad configuration with one privileged site as base", "expected %s" % exp,
                   "CNF %s" % got)] += 1
            if exp != got or exp:
                mism.append((name, "bad base", cstar))
    total = 0
    for k, v in sorted(tally.items(), key=str):
        print("[fixed]", k, v)
        if k[0] != "reflection and rotation by one site keep validity":
            total += v
    print("[fixed] systems:", len(systems))
    print("[fixed] instances with all rule variables fixed:", total)
    print("[fixed] disagreements between the CNF and the independent check:", len(mism), mism[:5])


if __name__ == "__main__":
    print("encoding_tests.py   kissat %s, python %s" % (C.solver_version("kissat"), sys.version.split()[0]))
    with C.tmpdir() as TMP:
        for p in sys.argv[1:]:
            t0 = time.time()
            globals()["part_" + p]()
            print("--- part %s done in %.0f s" % (p, time.time() - t0), flush=True)
