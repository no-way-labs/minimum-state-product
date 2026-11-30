#!/usr/bin/env python3
"""Rebuild and check the CLB ternary-strip systems for a range of n.

For each n the function `build_and_verify` of probes/clb_generalize_n.py
builds the system on the state vector (2,3,...,3,2) and checks it with
`verify_system` of probes/verifier.py (liveness, mutual exclusion, closure,
convergence, fairness, by enumeration of all 4*3^(n-2) configurations).  This
driver calls that function for n = N_MIN..N_MAX and prints one line per n.

Run from the repository root (Python 3 standard library):

    python3 probes/audit_v1.2/upper/clb_rerun.py 5 14

Exit status 0 means that every system in the range is valid, with a good
cycle of 3n-2 configurations.
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "probes"))
import clb_generalize_n as G  # noqa: E402


def main():
    n_min, n_max = int(sys.argv[1]), int(sys.argv[2])
    failures = 0
    print("%3s %10s %6s %6s %6s %6s %8s" % (
        "n", "product", "valid", "cycle", "good", "fixes", "time"))
    for n in range(n_min, n_max + 1):
        t0 = time.time()
        r = G.build_and_verify(n)
        dt = time.time() - t0
        res = r["result"]
        cycle = res.get("cycle_length") if r["valid"] else None
        good = len(res["good_configs"]) if r["valid"] else None
        print("%3d %10d %6s %6s %6s %6s %7.1fs" % (
            n, r["product"], r["valid"], cycle, good, r["liveness_fixes"], dt),
            flush=True)
        if not (r["valid"] and cycle == 3 * n - 2):
            failures += 1
    print("RESULT: %s" % ("PASS" if failures == 0 else "FAIL"))
    return failures


if __name__ == "__main__":
    sys.exit(main())
