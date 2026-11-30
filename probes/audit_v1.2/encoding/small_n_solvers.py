#!/usr/bin/env python3
"""The seven instances behind M_4 >= 24 and M_5 >= 96, with two solvers.

1. Runs the release script probes/satlab/verify_small_n_lower_bounds.py
   unchanged (kissat) and copies its output.
2. For each of the seven state vectors builds the CNF of
   sat_valid_system.build_cnf (root 0, rank width ceil(log2 product)),
   prints its SHA-256, and runs kissat and cadical on that one file.
3. Controls, where a valid system exists: (2,2,2,3) and (2,2,2,3,4), with
   both solvers; each model is checked by sat_valid_system.verify and by
   common.classify.

No solver proof (DRAT, LRAT) is produced or checked by this script.

Usage (kissat and cadical on PATH):
  python3 probes/audit_v1.2/encoding/small_n_solvers.py
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402

sys.path.insert(0, C.SATLAB)
import sat_valid_system as S  # noqa: E402

SEVEN = [(2, 2, 2, 2), (2, 2, 2, 2, 2), (2, 2, 2, 2, 3), (2, 2, 2, 2, 4),
         (2, 2, 2, 3, 3), (2, 2, 3, 2, 3), (2, 2, 2, 2, 5)]
CONTROLS = [(2, 2, 2, 3), (2, 2, 2, 3, 4)]
LIMIT = 840


def main():
    print("small_n_solvers.py   kissat %s, cadical %s, python %s"
          % (C.solver_version("kissat"), C.solver_version("cadical"), sys.version.split()[0]))
    print()
    print("1. probes/satlab/verify_small_n_lower_bounds.py, unchanged")
    p = subprocess.run([sys.executable, os.path.join(C.SATLAB, "verify_small_n_lower_bounds.py")],
                       capture_output=True, text=True)
    for line in (p.stdout + p.stderr).splitlines():
        print("   | " + line)
    print("   exit status %d" % p.returncode)
    print()
    print("2. the same CNF files with kissat and with cadical (root 0, full rank width)")
    with C.tmpdir() as tmp:
        for kind, vectors in (("lower bound", SEVEN), ("control", CONTROLS)):
            if kind == "control":
                print()
                print("3. controls")
            for ms in vectors:
                S.EXTRA_RULES, S.BASE, S.TIES = {}, None, []
                path = os.path.join(tmp, "v_%s.cnf" % "_".join(map(str, ms)))
                B = C.full_bits(ms)
                Rv, nv, ncl = S.build_cnf(ms, B, 0, path)
                sha = C.sha256_file(path)
                line = "   %-11s %-10s product %-2d rank bits %d vars %d clauses %d sha256 %s" % (
                    kind, ",".join(map(str, ms)), C.product(ms), B, nv, ncl, sha)
                for solver in ("kissat", "cadical"):
                    st, model, dt = C.run_solver(path, LIMIT, solver)
                    line += "\n        %-7s %s  %.1f s" % (solver, st, dt)
                    if st == "SATISFIABLE":
                        rules = S.decode_rules(ms, Rv, model)
                        ok, msg, L = S.verify(ms, rules)
                        line += "  verify=%s classify connected=%s cycle length %d" % (
                            ok, C.classify(ms, rules)["connected"], L)
                print(line, flush=True)
                os.remove(path)


if __name__ == "__main__":
    main()
