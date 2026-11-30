#!/usr/bin/env python3
"""crossval.py: cross-validation of three decision procedures for "the state
vector m admits a valid system".

  M1  probes/satlab/sat_valid_system.py (binary rank CNF, kissat).  Searches
      only systems whose cycle contains 0^n, with site 0 firing there to 1.
  M2  valid2.py (transitive closure or unary rank CNF, cadical), root choice
      free / min (no assumption) or zero (0^n on the cycle).
  M3  exsearch.c (explicit depth-first search, no SAT solver), plain or
      --base (0^n on the cycle).

Every system returned by any of them is checked with defcheck.check, which
evaluates the definition on the explicit configuration graph.

Subcommands
  controls   positive and negative controls
  table      all vectors with n = 3, product <= 27 and n = 4, product <= 36,
             one per class under rotation and reflection
  truth      exact sets of valid systems on small vectors, all methods
  fuzz       random instances with some rule entries fixed, M1 / M2 / M3
  dihedral   every ordered vector (n = 3, product <= 27; n = 4, product
             <= 36): the answer is constant on rotation/reflection classes;
             rotated, reflected and relabelled witnesses stay valid
  n5all      every ordered vector with n = 5 and product < 96, with M2
  bench      timings of the M2 variants on given vectors

Results are printed and written to results/<subcommand>.json.
"""
import argparse
import json
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SATLAB = os.environ.get("SATLAB_DIR", os.path.normpath(os.path.join(
    HERE, "..", "satlab")))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, SATLAB)
import defcheck  # noqa: E402
import valid2  # noqa: E402
import sat_valid_system as S1  # noqa: E402

TMP = tempfile.mkdtemp(prefix="crossval_")
EXS = os.path.join(TMP, "exsearch")
RESULTS = os.path.join(HERE, "results")
SHORT = {"SATISFIABLE": "SAT", "UNSATISFIABLE": "UNSAT"}


def build_exsearch():
    if not os.path.exists(EXS):
        subprocess.run(["cc", "-O2", "-o", EXS, os.path.join(HERE, "exsearch.c")],
                       check=True)


def vectors(n, maxprod):
    """All ordered vectors of length n, entries >= 2, product <= maxprod."""
    out = []

    def rec(prefix, prod):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        k = 2
        while prod * k * 2 ** (n - len(prefix) - 1) <= maxprod:
            rec(prefix + [k], prod * k)
            k += 1

    rec([], 1)
    return out


def classes(n, maxprod):
    return sorted({defcheck.canonical(v) for v in vectors(n, maxprod)},
                  key=lambda v: (product(v), v))


def product(v):
    p = 1
    for k in v:
        p *= k
    return p


def vstr(v):
    return ",".join(map(str, v))


def verify(ms, rules):
    return defcheck.check(ms, rules)[0]


def m1(ms, fixed=None):
    """(status, rules, raw result) of the first implementation, full rank
    width, root site 0, kissat."""
    ms = tuple(ms)
    S1.EXTRA_RULES = dict(fixed or {})
    try:
        r = S1.decide(ms, None, 0, 0, os.path.join(TMP, "m1.cnf"), False, "kissat")
    finally:
        S1.EXTRA_RULES = {}
    if not r["complete"]:
        raise RuntimeError("M1 rank width is not complete")
    st = SHORT.get(r["status"], "UNKNOWN")
    rules = None
    if st == "SAT":
        rules = {tuple(int(t) for t in k.split(",")): v
                 for k, v in r["rules"].items()}
    return st, rules, r


def m3(ms, base=False, fixed=None, maxsec=60, all_=False, noprune=False,
       listfile=None):
    """(status, first system as text or None, info) of the explicit search."""
    build_exsearch()
    cmd = [EXS, "--maxsec", str(maxsec)]
    if base:
        cmd.append("--base")
    if all_:
        cmd.append("--all")
    if noprune:
        cmd.append("--noprune")
    if listfile:
        cmd += ["--list", listfile]
    for (i, a, x, b), y in sorted((fixed or {}).items()):
        cmd += ["--fix", "%d,%d,%d,%d,%d" % (i, a, x, b, y)]
    cmd.append(vstr(ms))
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode not in (0, 10, 20):
        raise RuntimeError("exsearch failed: %s" % p.stderr)
    status, text, info = "UNKNOWN", None, {}
    for line in p.stdout.splitlines():
        if line.startswith("RESULT "):
            tok = line.split()
            status = {"VALID": "SAT", "NONE": "UNSAT"}.get(tok[1], "UNKNOWN")
            info = dict(t.split("=", 1) for t in tok[2:])
        elif line.startswith("SYSTEM "):
            text = line.split(None, 1)[1].strip()
    return status, text, info


M2_VARIANTS = [("free", "tc"), ("min", "tc"), ("min", "unary"),
               ("zero", "tc"), ("zero", "unary")]
COLUMNS = ["M1"] + ["M2 %s/%s" % v for v in M2_VARIANTS] + ["M3", "M3 base"]


def answers(ms, m3sec):
    """column -> (status, witness check: True / False / None)."""
    out = {}
    st, rules, raw = m1(ms)
    out["M1"] = (st, (verify(ms, rules) and bool(raw.get("verified")))
                 if st == "SAT" else None)
    for root, acyc in M2_VARIANTS:
        r = valid2.decide(ms, root, acyc, timeout=900)
        out["M2 %s/%s" % (root, acyc)] = (r["status"], r.get("valid"))
    for base in (False, True):
        st, text, _ = m3(ms, base=base, maxsec=m3sec)
        ok = verify(ms, defcheck.from_text(ms, text)) if st == "SAT" else None
        out["M3 base" if base else "M3"] = (st, ok)
    return out


def cell(a):
    st, ok = a
    if st == "UNKNOWN":
        return "t/o"
    return st + ("(BAD WITNESS)" if ok is False else "")


def agree(row):
    decided = {st for st, _ in row.values() if st != "UNKNOWN"}
    return len(decided) == 1 and all(ok is not False for _, ok in row.values())


def print_table(rows):
    print("| vector | product | " + " | ".join(COLUMNS) + " | agree |")
    print("|---|---|" + "---|" * (len(COLUMNS) + 1))
    for ms, row in rows:
        print("| (%s) | %d | %s | %s |" % (
            vstr(ms), product(ms), " | ".join(cell(row[c]) for c in COLUMNS),
            "yes" if agree(row) else "NO"))
    sys.stdout.flush()


def save(name, obj):
    os.makedirs(RESULTS, exist_ok=True)
    with open(os.path.join(RESULTS, name + ".json"), "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def rows_json(rows):
    return [{"m": list(ms), "product": product(ms), "agree": agree(row),
             "answers": {c: cell(row[c]) for c in COLUMNS}} for ms, row in rows]


def cmd_controls(args):
    expect = [((2, 2, 2), "SAT"), ((2, 2, 2, 3), "SAT"),
              ((2, 2, 2, 3, 4), "SAT"), ((2, 2, 2, 2), "UNSAT")]
    rows, bad = [], 0
    for ms, want in expect:
        row = answers(ms, args.m3sec)
        rows.append((ms, row))
        decided = {st for st, _ in row.values() if st != "UNKNOWN"}
        if decided != {want} or not agree(row):
            bad += 1
    print_table(rows)
    print("controls: %d of %d as expected" % (len(expect) - bad, len(expect)))
    save("controls", {"rows": rows_json(rows), "failures": bad})
    return 1 if bad else 0


def cmd_table(args):
    rows = []
    for n, maxprod in ((3, 27), (4, 36)):
        for ms in classes(n, maxprod):
            rows.append((ms, answers(ms, args.m3sec)))
    print_table(rows)
    bad = [vstr(ms) for ms, row in rows if not agree(row)]
    print("disagreements: %s" % (", ".join(bad) if bad else "none"))
    save("table", {"rows": rows_json(rows), "disagreements": bad})
    return 1 if bad else 0


def m2_enumerate(ms, root, acyc, cap):
    """Rule tables of all models (up to cap), by blocking clauses."""
    nv, clauses, F = valid2.encode(ms, root, acyc)
    path = os.path.join(TMP, "enum2.cnf")
    found = []
    while len(found) < cap:
        valid2.write_dimacs(path, nv, clauses)
        st, model, _ = valid2.run_solver(path)
        if st != "SAT":
            assert st == "UNSAT"
            return found, True
        rules = valid2.decode(ms, F, model)
        found.append(defcheck.to_text(ms, rules))
        block = []
        for (i, a, x, b), y in rules.items():
            if y == x:
                block += [F[(i, a, x, b, yy)] for yy in range(ms[i]) if yy != x]
            else:
                block.append(-F[(i, a, x, b, y)])
        clauses.append(block)
    return found, False


def m1_enumerate(ms, cap):
    P = product(ms)
    path = os.path.join(TMP, "enum1.cnf")
    R, nv, ncl = S1.build_cnf(tuple(ms), max(1, (P - 1).bit_length()), 0, path)
    with open(path) as f:
        body = f.read().split("\n", 1)[1]
    blocks, found = [], []
    while len(found) < cap:
        with open(path, "w") as f:
            f.write("p cnf %d %d\n" % (nv, ncl + len(blocks)))
            f.write(body)
            f.write("".join(blocks))
        status, model, _ = S1.run_solver(path, 0, "kissat")
        if not status.startswith("SAT"):
            assert status == "UNSATISFIABLE", status
            return found, True
        rules = S1.decode_rules(ms, R, model)
        found.append(defcheck.to_text(ms, rules))
        blocks.append(" ".join(str(-R[(i, a, x, b, y)])
                               for (i, a, x, b), y in rules.items()) + " 0\n")
    return found, False


def read_list(path):
    with open(path) as f:
        return [line.strip() for line in f if line.strip()]


def cmd_truth(args):
    """Exact sets of valid systems."""
    report, bad = [], 0
    zero = lambda ms: tuple([0] * len(ms))  # noqa: E731
    # The exact comparison is done only where the set of valid systems is
    # small.  A vector with more than --cap valid systems is counted and
    # skipped before any list is written: (2,2,3) has 36,886,980 of them,
    # and holding such a list in memory took several GB in a first version.
    for ms, do_noprune in (((2, 2, 2), True), ((2, 2, 3), False)):
        entry = {"m": list(ms)}
        lst = os.path.join(TMP, "list.txt")
        st, _, info = m3(ms, all_=True, maxsec=args.m3sec)
        if st == "UNKNOWN" or int(info["valid"]) > args.cap:
            entry["M3 pruned: valid systems"] = (
                int(info["valid"]) if st != "UNKNOWN"
                else "at least %s (time limit)" % info["valid"])
            entry["note"] = "more than --cap valid systems or time limit; exact comparison skipped"
            report.append(entry)
            print(entry)
            continue
        st, _, info = m3(ms, all_=True, listfile=lst, maxsec=args.m3sec)
        if st == "UNKNOWN":
            entry["note"] = "M3 --all hit the time limit; vector skipped"
            report.append(entry)
            print(entry)
            continue
        truth = read_list(lst)
        tset = set(truth)
        assert len(tset) == len(truth)
        entry["M3 pruned: valid systems"] = len(truth)
        entry["M3 pruned: nodes"] = int(info["nodes"])
        checks = {}
        # every listed system is valid by the definition checker
        cyc = {}
        allok = True
        for t in truth:
            ok, _, c = defcheck.check(ms, defcheck.from_text(ms, t))
            allok = allok and ok
            cyc[t] = c
        checks["all listed systems valid (defcheck)"] = allok
        with0 = {t for t in truth if zero(ms) in cyc[t]}
        pinned = {t for t in with0
                  if defcheck.from_text(ms, t)[(0, 0, 0, 0)] == 1}
        entry["with 0^n on the cycle"] = len(with0)
        entry["with 0^n on the cycle and site 0 firing there to 1"] = len(pinned)
        if do_noprune:
            st, _, info = m3(ms, all_=True, noprune=True, listfile=lst,
                             maxsec=args.m3sec * 20)
            entry["M3 noprune: rule families checked"] = int(info["leaves"])
            checks["M3 noprune set == M3 pruned set"] = (
                st != "UNKNOWN" and set(read_list(lst)) == tset)
        st, _, _ = m3(ms, all_=True, base=True, listfile=lst, maxsec=args.m3sec)
        checks["M3 --base set == systems with 0^n on the cycle"] = (
            st != "UNKNOWN" and set(read_list(lst)) == with0)
        if len(truth) <= args.cap:
            for root, acyc, want in (("free", "tc", tset), ("min", "unary", tset),
                                     ("zero", "tc", with0), ("zero", "unary", with0)):
                found, done = m2_enumerate(ms, root, acyc, args.cap + 1)
                checks["M2 %s/%s model set == expected set" % (root, acyc)] = (
                    done and len(found) == len(set(found)) and set(found) == want)
            found, done = m1_enumerate(ms, args.cap + 1)
            checks["M1 model set == pinned set"] = (
                done and len(found) == len(set(found)) and set(found) == pinned)
        else:
            rng = random.Random(1)
            sample = rng.sample(truth, min(args.sample, len(truth)))
            ok2 = True
            for t in sample:
                f = defcheck.from_text(ms, t)
                fx = [(i, a, x, b, y) for (i, a, x, b), y in f.items()]
                ok2 = ok2 and valid2.decide(ms, "free", "tc", fx)["status"] == "SAT"
                ok2 = ok2 and valid2.decide(ms, "min", "unary", fx)["status"] == "SAT"
            checks["M2 accepts %d sampled valid systems (all entries fixed)"
                   % len(sample)] = ok2
            found, _ = m2_enumerate(ms, "free", "tc", args.sample)
            checks["first %d M2 free/tc models are in the M3 set" % len(found)] = (
                set(found) <= tset)
            found, _ = m2_enumerate(ms, "zero", "unary", args.sample)
            checks["first %d M2 zero/unary models have 0^n on the cycle and "
                   "are in the M3 set" % len(found)] = set(found) <= with0
            found, _ = m1_enumerate(ms, args.sample)
            checks["first %d M1 models are in the pinned set" % len(found)] = (
                set(found) <= pinned)
            psample = rng.sample(sorted(pinned), min(args.sample, len(pinned)))
            ok1 = True
            for t in psample:
                f = defcheck.from_text(ms, t)
                ok1 = ok1 and m1(ms, f)[0] == "SAT"
            checks["M1 accepts %d sampled pinned systems (all entries fixed)"
                   % len(psample)] = ok1
        entry["checks"] = checks
        bad += sum(1 for v in checks.values() if not v)
        report.append(entry)
        print(json.dumps(entry, indent=1))
        sys.stdout.flush()
    print("truth: %d failed checks" % bad)
    save("truth", {"vectors": report, "failed_checks": bad})
    return 1 if bad else 0


def cmd_fuzz(args):
    rng = random.Random(args.seed)
    vecs = [(2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 3), (2, 2, 2, 3),
            (2, 2, 2, 4), (2, 3, 2, 3), (2, 2, 3, 3)]
    wit = {}
    for ms in vecs:
        st, rules, _ = m1(ms)
        assert st == "SAT" and verify(ms, rules), ms
        wit[ms] = rules
    counts = {"SAT": 0, "UNSAT": 0}
    undecided = {"M3": 0}
    disagreements = []
    for t in range(args.count):
        ms = rng.choice(vecs)
        ents = defcheck.neighbourhoods(ms)
        k = rng.randint(1, max(1, len(ents) // 2))
        q = rng.choice([1.0, 0.95, 0.8, 0.5])
        fixed = {}
        for e in rng.sample(ents, k):
            fixed[e] = wit[ms][e] if rng.random() < q else rng.randrange(ms[e[0]])
        zero = tuple([0] * len(ms))
        a1, rules1, _ = m1(ms, fixed)
        if a1 == "SAT":
            ok, _, cyc = defcheck.check(ms, rules1)
            if not (ok and zero in cyc and rules1[(0, 0, 0, 0)] == 1 and
                    all(rules1[e] == y for e, y in fixed.items())):
                a1 = "SAT(BAD WITNESS)"
        acyc = "tc" if t % 2 == 0 else "unary"
        r2 = valid2.decide(ms, "zero", acyc,
                           [(i, a, x, b, y) for (i, a, x, b), y in fixed.items()],
                           True)
        a2 = r2["status"]
        if a2 == "SAT" and not (r2["valid"] and r2["zero_on_cycle"] and
                                r2["rules"][(0, 0, 0, 0)] == 1):
            a2 = "SAT(BAD WITNESS)"
        f3 = dict(fixed)
        if f3.get((0, 0, 0, 0), 1) != 1:
            a3 = "UNSAT"
        else:
            f3[(0, 0, 0, 0)] = 1
            a3, text, _ = m3(ms, base=True, fixed=f3, maxsec=args.m3sec)
            if a3 == "SAT":
                f = defcheck.from_text(ms, text)
                ok, _, cyc = defcheck.check(ms, f)
                if not (ok and zero in cyc and all(f[e] == y for e, y in f3.items())):
                    a3 = "SAT(BAD WITNESS)"
        if a3 == "UNKNOWN":
            undecided["M3"] += 1
        decided = {a for a in (a1, a2, a3) if a != "UNKNOWN"}
        if len(decided) != 1 or not decided <= {"SAT", "UNSAT"}:
            disagreements.append({"m": list(ms), "fixed": sorted(
                [list(e) + [y] for e, y in fixed.items()]),
                "M1": a1, "M2": a2, "M3": a3, "acyc": acyc})
        else:
            counts[decided.pop()] += 1
    out = {"instances": args.count, "seed": args.seed, "agreed": counts,
           "M3 undecided (time limit)": undecided["M3"],
           "disagreements": disagreements}
    print(json.dumps(out, indent=1))
    save("fuzz", out)
    return 1 if disagreements else 0


def cmd_dihedral(args):
    rng = random.Random(7)
    report, bad = [], 0
    for n, maxprod in ((3, 27), (4, 36)):
        vs = sorted(vectors(n, maxprod), key=lambda v: (product(v), v))
        res = {}
        for v in vs:
            r = valid2.decide(v, "min", "tc")
            r0 = valid2.decide(v, "zero", "unary")
            res[v] = {"M2 min/tc": r["status"], "M2 zero/unary": r0["status"],
                      "M1": m1(v)[0]}
            tr = {"images": 0, "images_valid": 0, "mutants": 0, "mutants_same": 0}
            if r["status"] == "SAT":
                f = r["rules"]
                assert r["valid"]
                seen_vectors = set()
                samples = [(v, f, True)]
                ents = defcheck.neighbourhoods(v)
                for _ in range(20):          # one-entry mutations of the witness
                    g = dict(f)
                    e = rng.choice(ents)
                    g[e] = rng.choice([y for y in range(v[e[0]]) if y != f[e]])
                    samples.append((v, g, verify(v, g)))
                for (mv, fv, status) in samples:
                    images = []
                    for k in range(n):
                        m2_, f2 = defcheck.rotate(mv, fv, k)
                        images.append((m2_, f2))
                        images.append(defcheck.reflect(m2_, f2))
                    for _ in range(5):
                        perms = [rng.sample(range(k), k) for k in mv]
                        images.append(defcheck.relabel(mv, fv, perms))
                    for (mi, fi) in images:
                        same = verify(mi, fi) == status
                        if fv is f:
                            tr["images"] += 1
                            tr["images_valid"] += same
                            seen_vectors.add(mi)
                        else:
                            tr["mutants"] += 1
                            tr["mutants_same"] += same
                assert seen_vectors == defcheck.dihedral_class(v)
                if tr["images"] != tr["images_valid"] or tr["mutants"] != tr["mutants_same"]:
                    bad += 1
            res[v]["transforms"] = tr
        groups = {}
        for v in vs:
            groups.setdefault(defcheck.canonical(v), []).append(v)
        for rep in sorted(groups, key=lambda v: (product(v), v)):
            members = groups[rep]
            assert set(members) == defcheck.dihedral_class(rep)
            cols = ["M2 min/tc", "M2 zero/unary", "M1"]
            const = all(len({res[v][c] for v in members}) == 1 for c in cols)
            same = len({res[v][c] for v in members for c in cols}) == 1
            if not (const and same):
                bad += 1
            line = {"n": n, "class": list(rep), "members": len(members),
                    "answers": {vstr(v): [res[v][c] for c in cols] for v in members},
                    "constant on the class": const and same,
                    "witness images (rotations, reflections, relabellings) valid":
                        "%d/%d" % (sum(res[v]["transforms"]["images_valid"] for v in members),
                                   sum(res[v]["transforms"]["images"] for v in members)),
                    "mutant images with unchanged verdict":
                        "%d/%d" % (sum(res[v]["transforms"]["mutants_same"] for v in members),
                                   sum(res[v]["transforms"]["mutants"] for v in members))}
            report.append(line)
            print(json.dumps(line))
            sys.stdout.flush()
    print("dihedral: %d problems" % bad)
    save("dihedral", {"classes": report, "problems": bad})
    return 1 if bad else 0


def cmd_n5all(args):
    vs = sorted(vectors(5, 95), key=lambda v: (product(v), v))
    out, bad = [], 0
    for v in vs:
        r = valid2.decide(v, args.root, args.acyc, timeout=args.timeout)
        line = {"m": list(v), "class": list(defcheck.canonical(v)),
                "status": r["status"], "solve_s": r["solve_s"],
                "vars": r["vars"], "clauses": r["clauses"]}
        out.append(line)
        print(json.dumps(line))
        sys.stdout.flush()
    groups = {}
    for line in out:
        groups.setdefault(tuple(line["class"]), set()).add(line["status"])
    for rep, sts in sorted(groups.items()):
        if sts != {"UNSAT"}:
            bad += 1
    print("n5all (%s/%s): %d ordered vectors, %d classes, classes not all UNSAT: %d"
          % (args.root, args.acyc, len(out), len(groups), bad))
    save("n5all_%s_%s" % (args.root, args.acyc),
         {"root": args.root, "acyc": args.acyc, "timeout": args.timeout,
          "vectors": out, "classes_not_all_unsat": bad})
    return 1 if bad else 0


def cmd_bench(args):
    for vec in args.vec:
        ms = tuple(int(x) for x in vec.split(","))
        for root in args.roots.split(","):
            for acyc in args.acycs.split(","):
                r = valid2.decide(ms, root, acyc, timeout=args.timeout)
                print("%-12s %-5s %-6s %-8s vars %6d clauses %7d  %.1f s" % (
                    vec, root, acyc, r["status"], r["vars"], r["clauses"],
                    r["solve_s"]))
                sys.stdout.flush()
    return 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("controls", "table"):
        p = sub.add_parser(name)
        p.add_argument("--m3sec", type=float, default=60)
    p = sub.add_parser("truth")
    p.add_argument("--m3sec", type=float, default=120)
    p.add_argument("--cap", type=int, default=3000)
    p.add_argument("--sample", type=int, default=200)
    p = sub.add_parser("fuzz")
    p.add_argument("--count", type=int, default=300)
    p.add_argument("--seed", type=int, default=20261129)
    p.add_argument("--m3sec", type=float, default=20)
    sub.add_parser("dihedral")
    p = sub.add_parser("n5all")
    p.add_argument("--root", default="zero")
    p.add_argument("--acyc", default="tc")
    p.add_argument("--timeout", type=int, default=1800)
    p = sub.add_parser("bench")
    p.add_argument("vec", nargs="+")
    p.add_argument("--roots", default="free,min,zero")
    p.add_argument("--acycs", default="tc,unary")
    p.add_argument("--timeout", type=int, default=300)
    args = ap.parse_args()
    try:
        os.nice(10)
    except OSError:
        pass
    t0 = time.time()
    rc = {"controls": cmd_controls, "table": cmd_table, "truth": cmd_truth,
          "fuzz": cmd_fuzz, "dihedral": cmd_dihedral, "n5all": cmd_n5all,
          "bench": cmd_bench}[args.cmd](args)
    print("[%s done in %.0f s, exit %d]" % (args.cmd, time.time() - t0, rc))
    return rc


if __name__ == "__main__":
    sys.exit(main())
