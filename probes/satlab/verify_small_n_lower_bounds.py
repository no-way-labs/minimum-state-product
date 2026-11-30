#!/usr/bin/env python3
"""Complete SAT re-check of the lower bounds M_4 >= 24 and M_5 >= 96.

For n = 4 and n = 5 the script takes every state vector with all entries
>= 2 and product below the target (24 and 96), one representative per class
under rotation and reflection of the ring, and asks sat_valid_system.decide
whether the vector admits a valid system:

  n = 4:  (2,2,2,2)
  n = 5:  (2,2,2,2,2) (2,2,2,2,3) (2,2,2,2,4) (2,2,2,3,3) (2,2,3,2,3)
          (2,2,2,2,5)

The list is recomputed and compared with the one above before any solver
run.  The rank width is the full ceil(log2(product)), so the encoding is
complete: UNSATISFIABLE means that the vector admits no valid system.

Requires the SAT solver kissat on PATH (the recorded runs in
results/results_lb_n3_n4_n5.jsonl used kissat 4.0.4).  One core, about one
minute, nearly all of it on (2,2,2,2,5).  The CNF files go to a temporary
directory (under $TMPDIR if set) and are removed.

Prints one line per vector.  Exit status 0 if every vector is
UNSATISFIABLE, 1 otherwise, 2 if kissat is missing.

Usage:  python3 probes/satlab/verify_small_n_lower_bounds.py
"""
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sat_valid_system as S  # noqa: E402

SOLVER = "kissat"

# n -> (target product, state vectors with product below the target)
CASES = {
    4: (24, [(2, 2, 2, 2)]),
    5: (96, [(2, 2, 2, 2, 2), (2, 2, 2, 2, 3), (2, 2, 2, 2, 4),
             (2, 2, 2, 3, 3), (2, 2, 3, 2, 3), (2, 2, 2, 2, 5)]),
}


def canonical(v):
    """Least rotation or reflection of the vector."""
    n = len(v)
    forms = []
    for q in (tuple(v), tuple(v[::-1])):
        for r in range(n):
            forms.append(q[r:] + q[:r])
    return min(forms)


def vectors_below(n, target):
    """Canonical forms of all vectors on n sites with entries >= 2 and
    product < target."""
    found = set()

    def extend(prefix, prod):
        left = n - len(prefix)
        if left == 0:
            found.add(canonical(prefix))
            return
        m = 2
        while prod * m * 2 ** (left - 1) < target:
            extend(prefix + (m,), prod * m)
            m += 1

    extend((), 1)
    return found


def main():
    for n, (target, vectors) in sorted(CASES.items()):
        if vectors_below(n, target) != {canonical(v) for v in vectors} or \
                len(set(vectors)) != len(vectors_below(n, target)):
            print("error: the vector list for n = %d is not the complete list "
                  "of classes with product < %d" % (n, target))
            return 1
    if shutil.which(SOLVER) is None:
        sys.stderr.write(
            "error: the SAT solver '%s' was not found on PATH.\n"
            "This script needs kissat (https://github.com/arminbiere/kissat, "
            "version 4.x).\nInstall it, make sure `kissat --version` works, "
            "and run the script again.\n" % SOLVER)
        return 2
    bad = 0
    total = 0
    with tempfile.TemporaryDirectory(prefix="satlab_lb_") as tmp:
        for n, (target, vectors) in sorted(CASES.items()):
            for ms in vectors:
                cnf = os.path.join(tmp, "lb_%s.cnf" % "_".join(map(str, ms)))
                r = S.decide(ms, None, 0, 0, cnf, False, SOLVER)
                total += 1
                ok = r["status"] == "UNSATISFIABLE" and r["complete"]
                bad += 0 if ok else 1
                product = 1
                for m in ms:
                    product *= m
                print("n=%d  %-11s  product %2d < %d  rank bits %d (%s)  "
                      "vars %4d  clauses %5d  %s  %.1f s"
                      % (n, ",".join(map(str, ms)), product, target, r["bits"],
                         "complete" if r["complete"] else "NOT complete",
                         r["vars"], r["clauses"], r["status"], r["solve_s"]),
                      flush=True)
    if bad:
        print("FAILED: %d of %d vectors were not shown UNSATISFIABLE" % (bad, total))
        return 1
    print("All %d vectors are UNSATISFIABLE. M_4 >= 24 and M_5 >= 96." % total)
    return 0


if __name__ == "__main__":
    sys.exit(main())
