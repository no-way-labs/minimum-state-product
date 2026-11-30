#!/usr/bin/env python3
"""Write the witness files of the upper bounds: one JSON file per valid system.

The systems come from this repository, which the script reads from its root
(--repo DIR, default: the root, found from the location of this file):

  docs/verify_witnesses.py     witness_n4opt (2,2,2,3), witness_n4 (2,2,2,4),
                               witness_n5 .. witness_n8 (the absorber systems)
  probes/cup2_theorem.py       build_system(n): the CUP-2 rule on the ternary
                               strip (2,3,...,3,2), n = 4 .. 10
  probes/strip_cycle_stats.py  build_clb(n): the CLB rule on the same sizes,
                               n = 5 .. 10

and one system was found here: n = 3 on (2,2,2), by
`sat_valid_system.py 2,2,2 --rules` (table N3_RULES below).

Cross-checks of the CLB rule (skipped with --no-xcheck): for every n the table
of build_clb(n) is compared with the rule that probes/clb_generalize_n.py
passes to its verifier, and for n = 9 with the table of
probes/clb_witness_8748.py.

A file is written only if the system passes both verifiers:
sat_valid_system.verify (graph check: no sink, one directed cycle, every site
moves on it) and verify of docs/verify_witnesses.py (the v1.0 verifier).
The files have the format of save_witness.py.  After writing, every JSON file
in witnesses/ is read back and checked again with sat_valid_system.verify;
files that this script did not write are also checked with the v1.0
verifier.  The word "paper2" in the provenance strings and in the messages is
the working name of this paper's project.

  make_upper_bound_witnesses.py            write all files
  make_upper_bound_witnesses.py --dry-run  verify only, write nothing

Exit status 0 if every system is valid, 1 otherwise.
"""
import argparse
import importlib.util
import json
import math
import os
import sys

sys.dont_write_bytecode = True  # the source trees are read only: leave no .pyc files
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import sat_valid_system as S  # noqa: E402
import seeded_insert as SI  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))  # the repository root
WITNESS_DIR = os.path.join(ROOT, "witnesses")
DATE = "2026-11-29"

# n = 3 on (2,2,2): output of `sat_valid_system.py 2,2,2 --rules` with
# kissat 4.0.4.  Per-site tables keyed (left, self, right).
N3_MS = (2, 2, 2)
N3_RULES = (
    {(0, 0, 0): 1, (0, 0, 1): 0, (0, 1, 0): 1, (0, 1, 1): 0,
     (1, 0, 0): 0, (1, 0, 1): 0, (1, 1, 0): 0, (1, 1, 1): 1},
    {(0, 0, 0): 0, (0, 0, 1): 1, (0, 1, 0): 0, (0, 1, 1): 1,
     (1, 0, 0): 0, (1, 0, 1): 0, (1, 1, 0): 1, (1, 1, 1): 0},
    {(0, 0, 0): 0, (0, 0, 1): 1, (0, 1, 0): 1, (0, 1, 1): 1,
     (1, 0, 0): 0, (1, 0, 1): 0, (1, 1, 0): 0, (1, 1, 1): 1},
)

PAPER2_WITNESSES = [  # (function in docs/verify_witnesses.py, file name)
    ("witness_n4opt", "witness_n4_p24.json"),
    ("witness_n4", "witness_n4_p32.json"),
    ("witness_n5", "witness_n5_p96.json"),
    ("witness_n6", "witness_n6_p288.json"),
    ("witness_n7", "witness_n7_p864.json"),
    ("witness_n8", "witness_n8_p2592.json"),
]
CUP2_NS = range(4, 11)
CLB_NS = range(5, 11)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def in_range_keys(ms):
    n = len(ms)
    return {(i, a, x, b) for i in range(n) for a in range(ms[i - 1])
            for x in range(ms[i]) for b in range(ms[(i + 1) % n])}


def from_tables(tables):
    return {(i, a, x, b): y for i, t in enumerate(tables)
            for (a, x, b), y in t.items()}


def from_functions(ms, fs):
    return {(i, a, x, b): fs[i](a, x, b) for (i, a, x, b) in in_range_keys(ms)}


def to_tables(ms, rules):
    tables = [{} for _ in ms]
    for (i, a, x, b), y in rules.items():
        tables[i][(a, x, b)] = y
    return tables


def check(name, ms, rules, docs):
    """Both verifiers.  Returns (ok, cycle length, message)."""
    ms = tuple(ms)
    if set(rules) != in_range_keys(ms):
        return False, 0, "the rule table is not exactly the in-range triples"
    if not all(0 <= y < ms[i] for (i, _, _, _), y in rules.items()):
        return False, 0, "a rule output is out of range"
    ok, msg, L = S.verify(ms, rules)
    ok2 = bool(docs.verify(name, ms, tuple(to_tables(ms, rules)))) if docs else None
    return (ok and ok2 is not False), L, "sat_valid_system.verify: %s; paper2 verify: %s" % (
        msg, {True: "PASS", False: "FAIL", None: "not run"}[ok2])


def clb_generalize_rules(G, n):
    """The rule that clb_generalize_n.build_and_verify(n) hands to its
    verifier, as a table.  The verifier call is replaced by a recorder."""
    got = {}

    def record(ms, fs, verbose=False):
        got["ms"], got["fs"] = tuple(ms), fs
        return {"valid": True}

    old = G.verify_system
    G.verify_system = record
    try:
        res = G.build_and_verify(n)
    finally:
        G.verify_system = old
    assert res is not None and "fs" in got, "clb_generalize_n: the bounce cycle did not close"
    return got["ms"], from_functions(got["ms"], got["fs"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=ROOT,
                    help="the repository root, for docs/ and probes/ (read only)")
    ap.add_argument("--out", default=WITNESS_DIR, help="output directory")
    ap.add_argument("--no-xcheck", action="store_true",
                    help="skip the comparison of the CLB tables with clb_generalize_n.py "
                         "and clb_witness_8748.py")
    ap.add_argument("--dry-run", action="store_true", help="verify only, write nothing")
    a = ap.parse_args()

    probes = os.path.join(a.repo, "probes")
    sys.path.insert(0, probes)
    docs = load_module("p2w", os.path.join(a.repo, "docs", "verify_witnesses.py"))
    C2 = load_module("cup2_theorem", os.path.join(probes, "cup2_theorem.py"))
    SCS = load_module("strip_cycle_stats", os.path.join(probes, "strip_cycle_stats.py"))

    systems = []  # (file name, ms, rules, provenance)
    systems.append(("witness_n3_p8.json", N3_MS, from_tables(N3_RULES),
                    "sat_valid_system.py 2,2,2 --rules; kissat 4.0.4; %s" % DATE))
    for fn, name in PAPER2_WITNESSES:
        ms, tables = getattr(docs, fn)()
        systems.append((name, tuple(ms), from_tables(tables),
                        "paper2 docs/verify_witnesses.py %s(); "
                        "make_upper_bound_witnesses.py; %s" % (fn, DATE)))
    for n in CUP2_NS:
        ms, fs = C2.build_system(n)
        ms = tuple(ms)
        assert ms == tuple([2] + [3] * (n - 2) + [2])
        systems.append(("strip_cup2_n%d.json" % n, ms, from_functions(ms, fs),
                        "paper2 probes/cup2_theorem.py build_system(%d); "
                        "make_upper_bound_witnesses.py; %s" % (n, DATE)))
    if not a.no_xcheck:
        G = load_module("clb_generalize_n", os.path.join(probes, "clb_generalize_n.py"))
        W = load_module("clb_witness_8748", os.path.join(probes, "clb_witness_8748.py"))
    for n in CLB_NS:
        ms, rules = SCS.build_clb(n)[:2]
        ms = tuple(ms)
        assert ms == tuple([2] + [3] * (n - 2) + [2])
        prov = "paper2 probes/strip_cycle_stats.py build_clb(%d)" % n
        if not a.no_xcheck:
            gms, grules = clb_generalize_rules(G, n)
            assert gms == ms and grules == rules, \
                "CLB n=%d: build_clb differs from clb_generalize_n" % n
            prov += ", equal to the rule of probes/clb_generalize_n.py build_and_verify(%d)" % n
            if n == 9:
                assert W.build_system()[2] == rules, \
                    "CLB n=9: build_clb differs from clb_witness_8748"
                prov += " and of probes/clb_witness_8748.py build_system()"
            print("CLB n=%d: cross-checks passed" % n, flush=True)
        systems.append(("strip_clb_n%d.json" % n, ms, rules,
                        prov + "; make_upper_bound_witnesses.py; %s" % DATE))

    failed, written = [], set()
    for name, ms, rules, prov in systems:
        n = len(ms)
        P = math.prod(ms)
        print("%s  ms=%s  product=%d" % (name, list(ms), P), flush=True)
        ok, L, msg = check(name, ms, rules, docs)
        if not ok:
            print("  NOT VALID: %s" % msg, flush=True)
            failed.append(name)
            continue
        cyc = SI.cycle(ms, rules)
        assert len(cyc) == L
        fires = [0] * n
        for _, mv, _ in cyc:
            fires[mv] += 1
        start = min(c for c, _, _ in cyc)
        print("  valid (%s)  L=%d  fires=%s  cycle_start=%s" % (msg, L, fires, list(start)),
              flush=True)
        if a.dry_run:
            continue
        tables = to_tables(ms, rules)
        with open(os.path.join(a.out, name), "w") as f:
            json.dump({"ms": list(ms), "product": P,
                       "rules": [{",".join(map(str, k)): v for k, v in sorted(t.items())}
                                 for t in tables],
                       "cycle_start": list(start), "cycle_length": L,
                       "provenance": prov}, f, indent=0)
        written.add(name)

    # Read every file back.
    for name in sorted(os.listdir(a.out)):
        if not name.endswith(".json"):
            continue
        with open(os.path.join(a.out, name)) as f:
            d = json.load(f)
        ms = tuple(d["ms"])
        rules = {}
        for i, t in enumerate(d["rules"]):
            for k, y in t.items():
                x3 = tuple(int(v) for v in k.split(","))
                rules[(i,) + x3] = y
        ok, L, msg = check(name, ms, rules, None if name in written else docs)
        same = (math.prod(ms) == d["product"] and L == d["cycle_length"])
        print("read back %-26s n=%2d product=%6d L=%3d  %s" % (
            name, len(ms), d["product"], d["cycle_length"],
            "ok" if ok and same else "MISMATCH: " + msg), flush=True)
        if not (ok and same):
            failed.append(name)

    if failed:
        print("FAILED:", sorted(set(failed)))
        sys.exit(1)
    print("all systems valid; %d files written" % len(written))


if __name__ == "__main__":
    main()
