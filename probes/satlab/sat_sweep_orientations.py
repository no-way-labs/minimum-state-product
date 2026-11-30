#!/usr/bin/env python3
"""Run sat_valid_system.decide over every dihedral orientation of a multiset.

Usage: sat_sweep_orientations.py "2,2,2,4,3,3,3,3,3" --bits 9 --timeout 3600
                                 --jobs 7 --out results/NAME.jsonl
Each finished orientation appends one JSON line to --out.  A TIMEOUT line
means "not decided", never "no system exists".
"""
import argparse
import itertools
import json
import multiprocessing as mp
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sat_valid_system as S


def orientations(multiset):
    n = len(multiset)
    seen = set()
    out = []
    for p in set(itertools.permutations(multiset)):
        forms = []
        for q in (p, p[::-1]):
            for r in range(n):
                forms.append(q[r:] + q[:r])
        canon = min(forms)
        if canon not in seen:
            seen.add(canon)
            out.append(canon)
    return sorted(out)


def work(args):
    ms, bits, root, timeout, solver = args
    try:
        return S.decide(ms, bits, root, timeout, None, False, solver)
    except Exception as e:  # keep the sweep alive
        return {"ms": list(ms), "status": "ERROR", "error": repr(e)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("multiset")
    ap.add_argument("--bits", type=int, default=None)
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--out", required=True)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--root", default="first-max",
                    help="'first-max' = first site with the largest alphabet, "
                         "or an integer site index")
    ap.add_argument("--stop-on-sat", action="store_true")
    a = ap.parse_args()
    multiset = tuple(int(x) for x in a.multiset.split(","))
    done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            try:
                r = json.loads(line)
                if r.get("status", "").startswith(("SAT", "UNSAT")):
                    done.add(tuple(r["ms"]))
            except ValueError:
                pass
    tasks = []
    for ms in orientations(multiset):
        if ms in done:
            continue
        root = ms.index(max(ms)) if a.root == "first-max" else int(a.root)
        tasks.append((ms, a.bits, root, a.timeout, a.solver))
    print("orientations to run: %d (already decided: %d)" % (len(tasks),
                                                            len(done)),
          flush=True)
    with mp.Pool(a.jobs) as pool:
        for res in pool.imap_unordered(work, tasks):
            with open(a.out, "a") as f:
                f.write(json.dumps(res) + "\n")
            short = {k: v for k, v in res.items() if k != "rules"}
            print(short, flush=True)
            if a.stop_on_sat and res.get("verified"):
                pool.terminate()
                break


if __name__ == "__main__":
    main()
