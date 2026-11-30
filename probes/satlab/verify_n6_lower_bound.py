#!/usr/bin/env python3
"""Complete SAT check of the lower bound M_6 >= 288.

The script takes every state vector on six sites with all entries >= 2 and
product below 288, one representative per class under rotation and
reflection of the ring.  There are 22 classes.  It splits them in two:

  theorem  11 classes with four cyclically consecutive entries equal to 2.
           The four-binaries theorem of the paper excludes them, and the
           script runs no solver on them.
  SAT      the other 11 classes, with products from 144 to 256.  For each
           the script asks sat_valid_system.decide whether the vector
           admits a valid system.  The rank width is the full
           ceil(log2(product)), so the encoding is complete: UNSATISFIABLE
           means that the vector admits no valid system.

The root site of each formula is the first site with the largest number of
states, as in the recorded run.  The encoding is complete for every choice
of the root site.

Requires the SAT solver kissat on PATH.  The recorded run, stored in
results/results_lb_n6_below_288.jsonl, used kissat 4.0.4 and spent 14418.2 s
of solver time on the 11 classes (7.5 s to 4302.3 s per class), so a full
run takes four hours of solver time on the recorded host.  The
classes run one after the other on one core.  The CNF files go to a
temporary directory (under $TMPDIR if set) and are removed.  The solver
writes no proof of unsatisfiability.

Each run appends one JSON row to the output file (state vector, rank width,
complete, root site, numbers of variables and clauses, times, status,
solver, solver version).

Options:
  --list            print the 22 classes, their kind and the stored result
                    of each, check the stored file, and run nothing
  --classes LIST    run only these classes, separated by ';', for example
                    --classes "2,2,2,3,2,3;2,2,3,2,2,3"
  --time-limit SEC  solver limit per class in seconds (default 0: none);
                    a class that reaches the limit is not decided
  --solver NAME     solver command (default kissat)
  --out PATH        output file (default results/results_lb_n6_local.jsonl,
                    which is not a stored file of the repository; the stored
                    rows of results/results_lb_n6_rerun.jsonl were written
                    by this script and are not changed by a run)

Exit status 0 if every class that was run is UNSATISFIABLE with a complete
encoding (with --list: if the stored file holds such a row for each of the
11 SAT classes), 1 otherwise, 2 if the solver is missing.

Usage:  python3 probes/satlab/verify_n6_lower_bound.py --list
        python3 probes/satlab/verify_n6_lower_bound.py
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sat_valid_system as S  # noqa: E402
from verify_small_n_lower_bounds import canonical, vectors_below  # noqa: E402

N = 6
TARGET = 288
STORED = os.path.join(HERE, "results", "results_lb_n6_below_288.jsonl")
DEFAULT_OUT = os.path.join(HERE, "results", "results_lb_n6_local.jsonl")

# The 11 classes without four cyclically consecutive binary sites.  The list
# is recomputed and compared with this one before anything else is done.
SAT_CLASSES = [
    (2, 2, 2, 3, 2, 3), (2, 2, 3, 2, 2, 3),                      # 144
    (2, 2, 2, 3, 2, 4), (2, 2, 3, 2, 2, 4),                      # 192
    (2, 2, 2, 3, 3, 3), (2, 2, 3, 2, 3, 3), (2, 3, 2, 3, 2, 3),  # 216
    (2, 2, 2, 3, 2, 5), (2, 2, 3, 2, 2, 5),                      # 240
    (2, 2, 2, 4, 2, 4), (2, 2, 4, 2, 2, 4),                      # 256
]


def product(v):
    p = 1
    for m in v:
        p *= m
    return p


def full_bits(v):
    """ceil(log2(product)), the rank width of the complete encoding."""
    return max(1, (product(v) - 1).bit_length())


def has_four_binaries(v):
    """True if four cyclically consecutive entries equal 2."""
    n = len(v)
    return any(all(v[(j + k) % n] == 2 for k in range(4)) for j in range(n))


def root_site(v):
    """First site with the largest number of states."""
    return v.index(max(v))


def classes():
    """The 22 classes, sorted by product and then as tuples."""
    return sorted(vectors_below(N, TARGET), key=lambda v: (product(v), v))


def stored_rows():
    """canonical vector -> rows of the stored results file."""
    rows = {}
    if os.path.exists(STORED):
        with open(STORED) as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    rows.setdefault(canonical(tuple(r["ms"])), []).append(r)
    return rows


def unsat_row(v, rows):
    """A stored row that decides the class v negatively, or None."""
    for r in rows.get(v, []):
        if (r["status"] == "UNSATISFIABLE" and r["complete"]
                and r["bits"] >= full_bits(v) and r.get("tag") == "target"):
            return r
    return None


def fmt(v):
    return ",".join(map(str, v))


def list_classes():
    rows = stored_rows()
    missing = 0
    total = 0.0
    print("class         product  kind     stored result")
    for v in classes():
        kind = "theorem" if has_four_binaries(v) else "SAT"
        r = unsat_row(v, rows)
        if r is not None:
            text = "UNSATISFIABLE  rank bits %d  root %d  %.1f s" % (
                r["bits"], r["root"], r["solve_s"])
            if kind == "SAT":
                total += r["solve_s"]
        else:
            text = "no stored answer"
            if kind == "SAT":
                missing += 1
        print("%-12s  %7d  %-7s  %s" % (fmt(v), product(v), kind, text))
    for v, rs in sorted(rows.items()):
        for r in rs:
            if r.get("tag") != "target":
                print("control %s  product %d  %s  verified %s  %.1f s"
                      % (fmt(r["ms"]), product(r["ms"]), r["status"],
                         r.get("verified"), r["solve_s"]))
    n_thm = sum(1 for v in classes() if has_four_binaries(v))
    print("%d classes: %d theorem, %d SAT" % (
        len(classes()), n_thm, len(classes()) - n_thm))
    if missing:
        print("FAILED: %d SAT classes have no stored UNSATISFIABLE row with "
              "a complete encoding" % missing)
        return 1
    print("All %d SAT classes have a stored UNSATISFIABLE row with a complete "
          "encoding; solver time %.1f s in all." % (len(SAT_CLASSES), total))
    return 0


def solver_version(solver):
    try:
        p = subprocess.run([solver, "--version"], capture_output=True,
                           text=True)
        return (p.stdout.strip().splitlines() or ["unknown"])[0]
    except OSError:
        return "unknown"


def main():
    ap = argparse.ArgumentParser(
        description="Complete SAT check of M_6 >= 288.")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--classes", default="")
    ap.add_argument("--time-limit", type=int, default=0)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--out", default=DEFAULT_OUT)
    a = ap.parse_args()

    all_classes = classes()
    computed = [v for v in all_classes if not has_four_binaries(v)]
    if len(all_classes) != 22 or set(computed) != set(SAT_CLASSES) or \
            len(set(SAT_CLASSES)) != len(SAT_CLASSES):
        print("error: the class list is not the complete list of classes "
              "with product < %d" % TARGET)
        return 1
    if a.list:
        return list_classes()

    if a.classes:
        todo = []
        for part in a.classes.split(";"):
            v = canonical(tuple(int(x) for x in part.split(",")))
            if v not in all_classes:
                print("error: %s is not a class on six sites with product "
                      "< %d" % (part, TARGET))
                return 1
            todo.append(v)
    else:
        todo = computed
    if shutil.which(a.solver) is None:
        sys.stderr.write(
            "error: the SAT solver '%s' was not found on PATH.\n"
            "This script needs kissat (https://github.com/arminbiere/kissat, "
            "version 4.x).\nInstall it, make sure `kissat --version` works, "
            "and run the script again.\n" % a.solver)
        return 2
    version = solver_version(a.solver)
    rows = stored_rows()
    bad = 0
    with tempfile.TemporaryDirectory(prefix="satlab_lb6_") as tmp:
        for v in todo:
            cnf = os.path.join(tmp, "lb_%s.cnf" % "_".join(map(str, v)))
            r = S.decide(v, None, root_site(v), a.time_limit, cnf, False,
                         a.solver)
            r.pop("rules", None)
            r.update({"solver": os.path.basename(a.solver),
                      "solver_version": version, "tag": "rerun"})
            with open(a.out, "a") as f:
                f.write(json.dumps(r) + "\n")
            ok = r["status"] == "UNSATISFIABLE" and r["complete"]
            bad += 0 if ok else 1
            old = unsat_row(v, rows)
            if old is None:
                same = "no stored row"
            elif (old["vars"], old["clauses"], old["root"]) == \
                    (r["vars"], r["clauses"], r["root"]):
                same = "formula size as stored"
            else:
                same = "formula size DIFFERS from the stored row"
            print("n=6  %-11s  product %3d < %d  %s  rank bits %d (%s)  "
                  "root %d  vars %5d  clauses %5d  %s  %.1f s  %s"
                  % (fmt(v), product(v), TARGET,
                     "theorem" if has_four_binaries(v) else "SAT",
                     r["bits"], "complete" if r["complete"] else "NOT complete",
                     r["root"], r["vars"], r["clauses"], r["status"],
                     r["solve_s"], same), flush=True)
    if bad:
        print("FAILED: %d of %d classes were not shown UNSATISFIABLE"
              % (bad, len(todo)))
        return 1
    if set(todo) >= set(computed):
        print("All %d SAT classes are UNSATISFIABLE.  With the four-binaries "
              "theorem on the other 11 classes, M_6 >= 288." % len(computed))
    else:
        print("All %d classes that were run are UNSATISFIABLE." % len(todo))
    return 0


if __name__ == "__main__":
    sys.exit(main())
