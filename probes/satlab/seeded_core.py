#!/usr/bin/env python3
"""Core seeding: keep the rule tables of a contiguous block of sites of a known
valid system, place the block in a new ring, and ask SAT for the other sites.

Per instance the old system is relabelled so that a chosen old cycle
configuration c* (whose mover lies in the block) is 0^n; the new system is
asked to have 0^n' on its cycle with the same mover.  UNSAT is therefore only
UNSAT for this seed and this c*.

  seeded_core.py --src paper2:n7 --keep 3,4,5 --newms 2,2,3,4,3,3,2,3 \
                 --offset 1 --bits 8
"""
import argparse
import json
import time

import sat_valid_system as S
import seeded_insert as I


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--keep", required=True)
    ap.add_argument("--newms", required=True)
    ap.add_argument("--offset", type=int, required=True)
    ap.add_argument("--bits", type=int, required=True)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--climit", type=int, default=1)
    ap.add_argument("--cskip", type=int, default=0)
    ap.add_argument("--out", default="")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--tie", default="", help="new-ring sites sharing a table")
    ap.add_argument("--base", default="",
                    help="values of the tied sites at the base config, e.g. 0,1,1")
    a = ap.parse_args()
    ms, rules = I.load(a.src)
    n = len(ms)
    keep = [int(x) for x in a.keep.split(",")]
    new_ms = tuple(int(x) for x in a.newms.split(","))
    n2 = len(new_ms)
    pos = {j: (a.offset + t) % n2 for t, j in enumerate(keep)}
    for j, i in pos.items():
        assert (ms[j - 1], ms[j], ms[(j + 1) % n]) == (
            new_ms[i - 1], new_ms[i], new_ms[(i + 1) % n2]), (j, i)
    cyc = [t for t in I.cycle(ms, rules) if t[1] in pos]
    cyc = cyc[a.cskip:a.cskip + a.climit]
    print("seed", ms, "keep", keep, "->", new_ms, "instances", len(cyc), flush=True)
    for k, (c, mover, tgt) in enumerate(cyc):
        rl = I.relabel(ms, rules, c, mover, tgt)
        fixed = {(pos[j], x, y, z): v for (j, x, y, z), v in rl.items() if j in pos}
        S.EXTRA_RULES.clear()
        S.EXTRA_RULES.update(fixed)
        if a.tie:
            tie = [int(x) for x in a.tie.split(",")]
            S.TIES = [tie]
            base = [0] * n2
            if a.base:
                for site, v in zip(tie, a.base.split(",")):
                    base[site] = int(v)
            S.BASE = tuple(base)
        t0 = time.time()
        r = S.decide(new_ms, a.bits, pos[mover], a.timeout, None, False, "kissat")
        r.update({"src": a.src, "keep": keep, "offset": a.offset,
                  "ck": a.cskip + k, "fixed": len(fixed), "tie": a.tie, "base": a.base,
                  "wall_s": round(time.time() - t0, 1)})
        print({x: y for x, y in r.items() if x != "rules"}, flush=True)
        if a.out:
            with open(a.out, "a") as f:
                f.write(json.dumps(r) + "\n")
        if r.get("verified") and not a.all:
            return


if __name__ == "__main__":
    main()
