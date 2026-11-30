#!/usr/bin/env python3
"""Seeded extension: take a valid system on n sites, insert one new site, keep
the rules of every old site farther than `radius` from the insertion point, and
ask SAT for rules of the freed sites that make the n+1 system valid.

Extra assumption per instance (a restriction, so UNSAT is only UNSAT for this
seed): some cycle configuration of the new system projects to the chosen old
cycle configuration c*, with the same mover.  c* ranges over the old cycle.

  seeded_insert.py --src paper2:n7 --m 3 --bits 8
  seeded_insert.py --src jsonl:results/results_n9_p7776_b.jsonl:0 --m 3 --bits 9

Run from probes/satlab/.  `--src paper2:nK` loads witness_nK() from the v1.0
verifier docs/verify_witnesses.py; `--src jsonl:PATH:IDX` loads the IDX-th
verified row of a results file.
"""
import argparse
import importlib.util
import itertools
import json
import os
import sys
import time

import sat_valid_system as S

HERE = os.path.dirname(os.path.abspath(__file__))
P2 = os.path.join(HERE, "..", "..", "docs", "verify_witnesses.py")


def load(src):
    kind, _, rest = src.partition(":")
    if kind == "paper2":
        spec = importlib.util.spec_from_file_location("p2w", P2)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        ms, tables = getattr(mod, "witness_" + rest)()
        rules = {(i, a, x, b): y for i, t in enumerate(tables)
                 for (a, x, b), y in t.items()}
        return tuple(ms), rules
    path, _, idx = rest.rpartition(":")
    rows = [json.loads(l) for l in open(path)]
    rows = [r for r in rows if r.get("verified")]
    r = rows[int(idx)]
    rules = {tuple(int(t) for t in k.split(",")): v for k, v in r["rules"].items()}
    return tuple(r["ms"]), rules


def cycle(ms, rules):
    """List of (config, mover, new value) around the unique cycle."""
    n = len(ms)

    def step(c):
        for i in range(n):
            y = rules[(i, c[i - 1], c[i], c[(i + 1) % n])]
            if y != c[i]:
                return i, y
        raise ValueError("sink")

    c = tuple([0] * n)
    P = 1
    for m in ms:
        P *= m
    for _ in range(P + 1):
        i, y = step(c)
        c = c[:i] + (y,) + c[i + 1:]
    out, start = [], c
    while True:
        i, y = step(c)
        out.append((c, i, y))
        c = c[:i] + (y,) + c[i + 1:]
        if c == start:
            return out


def relabel(ms, rules, c, mover, tgt):
    """Per-site relabelling sending c to 0^n and the mover's target to 1."""
    n = len(ms)
    perm = []
    for i in range(n):
        order = [c[i]]
        if i == mover:
            order.append(tgt)
        order += [v for v in range(ms[i]) if v not in order]
        perm.append({v: k for k, v in enumerate(order)})
    return {(i, perm[i - 1][a], perm[i][x], perm[(i + 1) % n][b]): perm[i][y]
            for (i, a, x, b), y in rules.items()}


def instance(ms, rules, p, m_new, radius):
    """Insert a site of size m_new before old site p.  Returns (new ms, fixed
    rule entries, map old->new index)."""
    n = len(ms)
    new_ms = ms[:p] + (m_new,) + ms[p:]
    n2 = n + 1
    pos = {j: (j if j < p else j + 1) for j in range(n)}
    fixed = {}
    for (j, a, x, b), y in rules.items():
        i = pos[j]
        d = min((i - p) % n2, (p - i) % n2)
        if d > radius:
            fixed[(i, a, x, b)] = y
    return new_ms, fixed, pos


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--m", type=int, default=3)
    ap.add_argument("--bits", type=int, required=True)
    ap.add_argument("--radius", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--pos", default="")
    ap.add_argument("--cstep", type=int, default=1)
    ap.add_argument("--climit", type=int, default=0)
    ap.add_argument("--out", default="")
    ap.add_argument("--all", action="store_true", help="do not stop at first SAT")
    a = ap.parse_args()
    ms, rules = load(a.src)
    ok, msg, L = S.verify(ms, rules)
    print("seed", ms, msg, "L=%d" % L, flush=True)
    assert ok
    cyc = cycle(ms, rules)[::a.cstep]
    if a.climit:
        cyc = cyc[:a.climit]
    n = len(ms)
    positions = [int(x) for x in a.pos.split(",")] if a.pos else list(range(n))
    for p in positions:
        for k, (c, mover, tgt) in enumerate(cyc):
            rl = relabel(ms, rules, c, mover, tgt)
            new_ms, fixed, pos = instance(ms, rl, p, a.m, a.radius)
            S.EXTRA_RULES.clear()
            S.EXTRA_RULES.update(fixed)
            t0 = time.time()
            r = S.decide(new_ms, a.bits, pos[mover], a.timeout, None, False,
                         "kissat")
            r.update({"src": a.src, "p": p, "ck": k * a.cstep, "radius": a.radius,
                      "fixed": len(fixed), "wall_s": round(time.time() - t0, 1)})
            short = {x: y for x, y in r.items()
                     if x in ("ms", "p", "ck", "status", "verified", "verify_msg",
                              "cycle_length", "solve_s", "fixed")}
            print(short, flush=True)
            if a.out:
                with open(a.out, "a") as f:
                    f.write(json.dumps(r) + "\n")
            if r.get("verified") and not a.all:
                return


if __name__ == "__main__":
    main()
