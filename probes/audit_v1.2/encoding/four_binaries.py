#!/usr/bin/env python3
"""State vectors with four cyclically consecutive binary sites: what the
complete encoding decides.

The statement "no valid system has four cyclically consecutive binary
processors" is false at n = 3 (the vector (2,2,2) satisfies the index
condition and carries valid systems) and is open for n >= 5.  This script
records the decided cases beyond the all-binary vectors (for those see
all_binary.py) and beyond the vectors (2,2,2,2,m), m = 3, 4, 5, at n = 5
(for those see small_n_solvers.py).

part n6      sat_valid_system.decide at full rank width on the three n = 6
             vectors (2,2,2,2,2,3), (2,2,2,2,2,4), (2,2,2,2,3,3), with kissat
             and with cadical on the same CNF file.
part n6rest  the other seven n = 6 classes with product below 288 and four
             or more consecutive binary sites, kissat, limit 100 s each.
part p96     (2,2,2,2,5) with the root at the 5-state site (a second complete
             decision of that vector), then (2,2,2,2,6), product 96, with the
             root at the 6-state site, limit 840 s.

An UNKNOWN status decides nothing.

Usage (kissat and cadical on PATH):
  python3 probes/audit_v1.2/encoding/four_binaries.py n6 n6rest p96
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402

sys.path.insert(0, C.SATLAB)
import sat_valid_system as S  # noqa: E402


def has_four(ms):
    n = len(ms)
    return any(all(ms[(j + k) % n] == 2 for k in range(4)) for j in range(n))


def run(tmp, ms, root, limit, solvers=("kissat",)):
    S.EXTRA_RULES, S.BASE, S.TIES = {}, None, []
    path = os.path.join(tmp, "f_%s_r%d.cnf" % ("_".join(map(str, ms)), root))
    B = C.full_bits(ms)
    Rv, nv, ncl = S.build_cnf(ms, B, root, path)
    sha = C.sha256_file(path)[:16]
    line = "   %-12s product %-3d four consecutive binaries=%s root %d rank bits %d vars %d clauses %d sha256[:16] %s" % (
        ",".join(map(str, ms)), C.product(ms), has_four(ms), root, B, nv, ncl, sha)
    for solver in solvers:
        st, model, dt = C.run_solver(path, limit, solver)
        line += "\n        %-7s %s  %.1f s (limit %d s)" % (solver, st, dt, limit)
        if st == "SATISFIABLE":
            rules = S.decode_rules(ms, Rv, model)
            ok, msg, L = S.verify(ms, rules)
            line += "  verify=%s classify connected=%s cycle length %d" % (
                ok, C.classify(ms, rules)["connected"], L)
            line += "\n        rules %s" % {",".join(map(str, k)): v for k, v in sorted(rules.items())}
    print(line, flush=True)
    os.remove(path)


def part_n6(tmp):
    print("part n6: three n = 6 vectors, kissat and cadical")
    for ms in ((2, 2, 2, 2, 2, 3), (2, 2, 2, 2, 2, 4), (2, 2, 2, 2, 3, 3)):
        run(tmp, ms, 0, 600, ("kissat", "cadical"))


def part_n6rest(tmp):
    print("part n6rest: the other n = 6 classes below 288 with four or more consecutive binary sites")
    for ms in ((2, 2, 2, 2, 2, 5), (2, 2, 2, 2, 2, 6), (2, 2, 2, 2, 3, 4), (2, 2, 2, 2, 2, 7),
               (2, 2, 2, 2, 3, 5), (2, 2, 2, 2, 2, 8), (2, 2, 2, 2, 4, 4)):
        run(tmp, ms, 0, 100)


def part_p96(tmp):
    print("part p96: n = 5, root at the non-binary site")
    run(tmp, (2, 2, 2, 2, 5), 4, 840)
    run(tmp, (2, 2, 2, 2, 6), 4, 840)


if __name__ == "__main__":
    print("four_binaries.py   kissat %s, cadical %s, python %s"
          % (C.solver_version("kissat"), C.solver_version("cadical"), sys.version.split()[0]))
    with C.tmpdir() as tmp:
        for p in sys.argv[1:]:
            t0 = time.time()
            globals()["part_" + p](tmp)
            print("--- part %s done in %.0f s" % (p, time.time() - t0), flush=True)
