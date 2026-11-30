#!/usr/bin/env python3
"""Rerun of the z3 encoding of the relaxed convention (properties (1) to (5),
central daemon) on the six classes of n = 5 state vectors with product below
96, on the control (2,2,2,3,4), and on four n = 6 vectors.

The script docs/m5rel/smt_relaxed_n5_n6.py is called unchanged, once per
ordered state vector, with --sym-break (0^n good, processor 0 the only
privileged processor there, moving to 1).  The control is run with --verify,
which passes the rule table found by z3 to docs/m5rel/relaxed_verifier.py.

Needs the Python package z3-solver (the pins of requirements.txt give
z3-solver 4.16.0); run this file with an interpreter that has it:
  python3.13 probes/audit_v1.2/encoding/z3_relaxed.py
"""
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SCRIPT = os.path.join(ROOT, "docs", "m5rel", "smt_relaxed_n5_n6.py")

RUNS = [("below 96", "2,2,2,2,2", []), ("below 96", "2,2,2,2,3", []), ("below 96", "2,2,2,2,4", []),
        ("below 96", "2,2,2,3,3", []), ("below 96", "2,2,3,2,3", []), ("below 96", "2,2,2,2,5", []),
        ("control", "2,2,2,3,4", ["--verify"]),
        ("n = 6", "2,2,2,2,2,2", []), ("n = 6", "2,2,2,2,2,3", []), ("n = 6", "2,2,2,2,2,4", []),
        ("n = 6", "2,2,2,2,3,3", [])]


def main():
    import z3
    print("z3_relaxed.py   z3 %s, python %s" % (z3.get_version_string(), sys.version.split()[0]))
    total = 0.0
    for kind, ms, extra in RUNS:
        cmd = [sys.executable, SCRIPT, "--ms", ms, "--sym-break", "--timeout", "840"] + extra
        t0 = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
        wall = time.time() - t0
        out = p.stdout + p.stderr
        verdict = re.search(r"Verdict:\s*(\w+)\s*\(([\d.]+)s\)", out)
        setup = re.search(r"SMT setup:.*", out)
        ver = re.search(r"relaxed_verifier:.*", out)
        line = "   %-9s %-12s %s | verdict %s, z3 time %s s, wall %.1f s" % (
            kind, ms, setup.group(0) if setup else "", verdict.group(1) if verdict else "?",
            verdict.group(2) if verdict else "?", wall)
        if ver:
            line += " | " + ver.group(0)
        print(line, flush=True)
        if kind == "below 96" and verdict:
            total += float(verdict.group(2))
    print("   sum of the z3 times on the six classes below 96: %.1f s" % total)


if __name__ == "__main__":
    main()
