#!/usr/bin/env python3
"""make_certs.py: regenerate and recheck, from scratch, the unsatisfiability
certificates behind M_4 >= 24 and M_5 >= 96.

For each of the seven state vectors
  (2,2,2,2)
  (2,2,2,2,2) (2,2,2,2,3) (2,2,2,2,4) (2,2,2,3,3) (2,2,3,2,3) (2,2,2,2,5)
and for each of two CNF encodings of "the vector admits a valid system"
  enc1  probes/satlab/sat_valid_system.py, build_cnf at full rank width,
        root site 0 (the encoding behind the published claim; not modified)
  enc2  valid2.py in this directory (independent second encoding)
the script runs three stages:
  kissat   (enc1 only) kissat with a binary DRAT proof, proofs/*.kissat.drat,
           size and sha256 recorded, proof checked with drat_fwd.c, the small
           forward DRAT checker of this directory.  No established DRAT
           checker (drat-trim, dpr-trim, cake_lpr, gratchk) is installed and
           none is available as a Homebrew formula.
  cadical  cadical with a binary LRAT proof, proofs/*.cadical.lrat.  If the
           proof has at most --lean-max-bytes bytes it is checked against
           the CNF file with check_lrat.lean, that is with
           Std.Tactic.BVDecide.LRAT.check of the Lean 4 standard library
           (formally verified: check_sound).  The clause count, the literal
           count and the token checksum reported by the Lean reader are
           compared with the values computed here from the same file.
  cases    for a formula F whose single LRAT proof is too large for one
           Lean check (the check holds the proof in memory): take clauses
           (l_1 or ... or l_q) of F itself and certify the formulas
           F + unit clauses separately, one literal from each of the first
           --presplit split clauses (cadical LRAT proof, Lean check); a case
           whose proof is still too large is split on the next clause.
           Every satisfying assignment of F satisfies one literal of each
           clause of F, so F is unsatisfiable if all cases are.  The split
           clauses are the all-positive clauses of F of length
           max(n, max m) that contain no variable fixed by a unit clause of
           F, in file order.  Case proofs are deleted after the check;
           their sha256 values are recorded.
Both checkers are also run on inputs that they must reject (a proof paired
with the wrong formula, a truncated proof).

One solver or checker process at a time, at low priority.  Outputs:
certificates.json, CERTIFICATES.md, SHA256SUMS and .gitignore (lists the
proof files over 30 MB, which are not part of the repository).

Exit status 0 iff every item processed is UNSATISFIABLE with a VERIFIED LRAT
proof (or VERIFIED in all cases), every kissat proof is VERIFIED by drat_fwd,
and the negative controls are rejected.  Exit status 1: nothing was rejected,
but a Lean check was not run or is incomplete.  Exit status 2: a solver
answered SATISFIABLE, a checker rejected a proof, or a negative control was
accepted.

Memory.  The Lean check holds the proof in memory.  Measured resident set
sizes: 556 MB for a 41 kB proof, 674 MB for 11.5 MB, 847 MB for 25 MB.
--lean-max-bytes is capped at 40 MB unless the environment variable
CERTS_ALLOW_LARGE_LEAN is set.  The cases stage is not a default stage: for
(2,2,2,2,5) it did not finish within 13 minutes (results/cases_2_2_2_2_5.json).

Usage: make_certs.py [--only enc1|enc2] [--vectors "2,2,2,2;2,2,2,2,3"]
                     [--stages kissat,cadical,cases] [--merge]
                     [--presplit K] [--time-budget SEC]
                     [--enc2-timeout SEC] [--lean-max-bytes N]
--merge keeps the records of certificates.json for the items and stages
that this run does not recompute.
"""
import argparse
import hashlib
import itertools
import json
import os
import platform
import resource
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SATLAB = os.environ.get("SATLAB_DIR", os.path.normpath(os.path.join(
    HERE, "..", "satlab")))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, SATLAB)
import valid2  # noqa: E402
import sat_valid_system as S1  # noqa: E402

VECTORS = [(2, 2, 2, 2), (2, 2, 2, 2, 2), (2, 2, 2, 2, 3), (2, 2, 2, 2, 4),
           (2, 2, 2, 3, 3), (2, 2, 3, 2, 3), (2, 2, 2, 2, 5)]
# enc2 variants certified for each vector: (root, acyc); see valid2.py.
ENC2_DEFAULT = [("zero", "tc")]
ENC2_RUNS = {}
# Number of split clauses used at once in the cases stage (default 1).
PRESPLIT = {(2, 2, 2, 2, 5): 2}
LEAN_TOOLCHAIN = os.environ.get("LEAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")
LEAN = ["lean", "+" + LEAN_TOOLCHAIN, "--run", os.path.join(HERE, "check_lrat.lean")]
BIN = os.path.join(HERE, "bin")
DRAT_FWD = os.path.join(BIN, "drat_fwd")
LIMIT = 30 * 1000 * 1000
MOD = 2305843009213693951
MAX_SPLIT_DEPTH = 4
# The Lean check was measured at 556 MB resident for a 41 kB proof and at
# 674 MB for an 11.5 MB proof; 30 MB keeps it under 1 GB.
LEAN_MAX_BYTES = 30 * 10 ** 6


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 22)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run(cmd):
    """(exit status, stdout, stderr, wall seconds, cpu seconds)."""
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    wall = time.time() - t0
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
    return p.returncode, p.stdout, p.stderr, round(wall, 2), round(cpu, 2)


def first_line(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True).stdout.strip().splitlines()[0]
    except (OSError, IndexError):
        return "not found"


def read_clauses(path):
    nv, clauses, cur = None, [], []
    with open(path) as f:
        for line in f:
            if line.startswith("c"):
                continue
            if line.startswith("p"):
                nv = int(line.split()[2])
                continue
            for tok in line.split():
                t = int(tok)
                if t == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(t)
    return nv, clauses


def cnf_stats(path):
    """Header values, clause count, literal count and token checksum
    (same definition as in check_lrat.lean)."""
    nv = ncl = None
    clauses = lits = 0
    h = 0
    with open(path) as f:
        for line in f:
            if line.startswith("c"):
                continue
            if line.startswith("p"):
                _, _, a, b = line.split()
                nv, ncl = int(a), int(b)
                continue
            for tok in line.split():
                t = int(tok)
                h = (h * 31 + 2 * abs(t) + (1 if t < 0 else 0)) % MOD
                if t == 0:
                    clauses += 1
                else:
                    lits += 1
    if clauses != ncl:
        raise RuntimeError("%s: header says %s clauses, file has %d" % (path, ncl, clauses))
    return nv, ncl, lits, h


def solver_status(rc, out):
    status = "UNKNOWN"
    for line in out.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
    if (status == "UNSATISFIABLE") != (rc == 20) or (status == "SATISFIABLE") != (rc == 10):
        raise RuntimeError("solver exit status %d does not match answer %s" % (rc, status))
    return status


def verdict(rc, out):
    return "VERIFIED" if rc == 0 and "s VERIFIED" in out.splitlines() else "NOT VERIFIED"


def lean_check(cnf, lrat):
    """Run check_lrat.lean; the verdict counts only if the formula that the
    Lean reader reports is the formula of the file."""
    nv, ncl, lits, chk = cnf_stats(cnf)
    rc, out, err, wall, cpu = run(LEAN + [cnf, lrat])
    info = {}
    for line in out.splitlines():
        if line.startswith("c "):
            for tok in line.split()[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    info.setdefault(k, v)
    same = (info.get("clauses") == str(ncl) and info.get("literals") == str(lits)
            and info.get("checksum") == str(chk) and info.get("max_var") is not None
            and int(info["max_var"]) <= nv)
    ok = verdict(rc, out) == "VERIFIED" and same
    return {"verdict": "VERIFIED" if ok else "NOT VERIFIED", "exit": rc,
            "wall_s": wall, "cpu_s": cpu, "formula_read_matches_file": same,
            "lrat_steps": info.get("steps"), "rat_steps": info.get("rat_steps"),
            "check_ms": info.get("check_ms"),
            "stderr_tail": err[-300:] if rc not in (0, 1) else ""}


def certify_cases(m, cnf, stem, lean_max, timeout, presplit, budget):
    """Cases stage; see the module docstring."""
    nv, clauses = read_clauses(cnf)
    fixed = {abs(c[0]) for c in clauses if len(c) == 1}
    q = max(len(m), max(m))
    cands = [c for c in clauses if len(c) == q and min(c) > 0
             and not any(v in fixed for v in c)][:MAX_SPLIT_DEPTH]
    if not cands:
        return {"verdict": "NOT RUN (proof too large, no split clause)"}
    with open(cnf) as f:
        body = f.read().split("\n", 1)[1]
    cases = []
    tot = {"cadical": 0.0, "lean": 0.0, "bad": 0, "leaves": 0, "bytes": 0}
    deadline = time.time() + budget if budget else None

    def rec(units):
        entry = {"units": list(units)}
        cases.append(entry)
        if deadline and time.time() > deadline:
            entry["lean"] = "NOT RUN (time budget)"
            tot["bad"] += 1
            return
        tag = "".join("_%d" % u for u in units)
        cube = os.path.join(HERE, "proofs", "%s.case%s.cnf" % (stem, tag))
        lrat = os.path.join(HERE, "proofs", "%s.case%s.lrat" % (stem, tag))
        with open(cube, "w") as f:
            f.write("p cnf %d %d\n" % (nv, len(clauses) + len(units)))
            f.write(body)
            f.write("".join("%d 0\n" % u for u in units))
        cmd = ["cadical", "-q", "--lrat"] + (["-t", str(timeout)] if timeout else []) + [cube, lrat]
        rc, out, err, wall, cpu = run(cmd)
        status = solver_status(rc, out)
        tot["cadical"] += cpu
        entry.update({"cadical": status, "cadical_cpu_s": cpu, "cnf_sha256": sha256(cube)})
        if status == "UNSATISFIABLE":
            entry["lrat_bytes"] = os.path.getsize(lrat)
            if entry["lrat_bytes"] <= lean_max:
                entry["lrat_sha256"] = sha256(lrat)
                res = lean_check(cube, lrat)
                tot["lean"] += res["cpu_s"]
                tot["leaves"] += 1
                tot["bytes"] += entry["lrat_bytes"]
                entry["lean"] = res["verdict"]
                entry["lean_cpu_s"] = res["cpu_s"]
                if res["verdict"] != "VERIFIED":
                    tot["bad"] += 1
            elif len(units) < len(cands):
                entry["lean"] = "split on clause %s" % cands[len(units)]
            else:
                entry["lean"] = "NOT RUN (proof too large, split depth exhausted)"
                tot["bad"] += 1
        else:
            entry["lean"] = "NOT RUN"
            tot["bad"] += 1
        for path in (cube, lrat):
            if os.path.exists(path):
                os.remove(path)
        if entry["lean"].startswith("split"):
            for lit in cands[len(units)]:
                rec(units + [lit])

    for combo in itertools.product(*cands[:max(1, min(presplit, len(cands)))]):
        rec(list(combo))
    nver = sum(1 for c in cases if c.get("lean") == "VERIFIED")
    nrej = sum(1 for c in cases if c.get("lean") == "NOT VERIFIED")
    nnot = sum(1 for c in cases if str(c.get("lean", "")).startswith("NOT RUN"))
    if nrej:
        text = "NOT VERIFIED (%d cases rejected)" % nrej
    elif tot["bad"]:
        text = "INCOMPLETE: %d cases VERIFIED, 0 rejected, %d not run" % (nver, nnot)
    else:
        text = "VERIFIED in %d cases" % tot["leaves"]
    return {"verdict": text,
            "split_clauses": cands, "cases": cases, "case_lrat_bytes_total": tot["bytes"],
            "cpu_s": round(tot["lean"], 2), "cadical_cases_cpu_s": round(tot["cadical"], 2)}


def certify(rec, old, cnf, stem, with_kissat, timeout, a, stages):
    nv, ncl, lits, chk = cnf_stats(cnf)
    rec.update({"cnf": os.path.relpath(cnf, HERE), "cnf_vars": nv,
                "cnf_clauses": ncl, "cnf_literals": lits, "cnf_checksum": chk,
                "cnf_bytes": os.path.getsize(cnf), "cnf_sha256": sha256(cnf)})
    old = old if old and old.get("cnf_sha256") == rec["cnf_sha256"] else {}
    if with_kissat and "kissat" in stages:
        proof = os.path.join(HERE, "proofs", stem + ".kissat.drat")
        if os.path.exists(proof):
            os.remove(proof)
        rc, out, err, wall, cpu = run(["kissat", "-q", cnf, proof])
        status = solver_status(rc, out)
        rec["kissat"] = {"status": status, "wall_s": wall, "cpu_s": cpu}
        if status == "UNSATISFIABLE":
            rec["kissat"].update({
                "proof": os.path.relpath(proof, HERE), "proof_format": "binary DRAT",
                "proof_bytes": os.path.getsize(proof), "proof_sha256": sha256(proof)})
            rc, out, err, wall, cpu = run([DRAT_FWD, cnf, proof])
            rec["kissat"]["drat_fwd"] = {
                "verdict": verdict(rc, out), "exit": rc, "wall_s": wall, "cpu_s": cpu,
                "stats": " | ".join(x[2:] for x in out.splitlines()
                                    if x.startswith("c ")) + err[-200:]}
    elif with_kissat and "kissat" in old:
        rec["kissat"] = old["kissat"]
    if "cadical" in stages:
        lrat = os.path.join(HERE, "proofs", stem + ".cadical.lrat")
        if os.path.exists(lrat):
            os.remove(lrat)
        cmd = ["cadical", "-q", "--lrat"] + (["-t", str(timeout)] if timeout else []) + [cnf, lrat]
        rc, out, err, wall, cpu = run(cmd)
        status = solver_status(rc, out)
        rec["cadical"] = {"status": status if status != "UNKNOWN" else "TIMEOUT (%d s)" % timeout,
                          "wall_s": wall, "cpu_s": cpu}
        rec["lean"] = {"verdict": "NOT RUN"}
        if status != "UNSATISFIABLE":
            if os.path.exists(lrat):
                os.remove(lrat)
        else:
            size = os.path.getsize(lrat)
            rec["cadical"].update({"proof": os.path.relpath(lrat, HERE),
                                   "proof_format": "binary LRAT", "proof_bytes": size,
                                   "proof_sha256": sha256(lrat)})
            if size <= a.lean_max_bytes:
                rec["lean"] = lean_check(cnf, lrat)
            else:
                rec["lean"] = {"verdict": "NOT RUN (proof larger than --lean-max-bytes)"}
    elif "cadical" in old:
        rec["cadical"] = old["cadical"]
        rec["lean"] = old.get("lean", {"verdict": "NOT RUN"})
    cad = rec.get("cadical", {})
    if ("cases" in stages and cad.get("status") == "UNSATISFIABLE"
            and cad.get("proof_bytes", 0) > a.lean_max_bytes
            and not rec.get("lean", {}).get("verdict", "").startswith("VERIFIED")):
        presplit = a.presplit or PRESPLIT.get(tuple(rec["m"]), 1)
        rec["lean"] = certify_cases(rec["m"], cnf, stem, a.lean_max_bytes, timeout,
                                    presplit, a.time_budget)
        rec["lean"]["note"] = ("the single proof (%d bytes) exceeds --lean-max-bytes (%d); "
                               "checked by case split" % (cad["proof_bytes"], a.lean_max_bytes))


def negative_controls(records):
    """Inputs that both checkers must reject.  List of (description, rejected)."""
    def p(rel):
        return os.path.join(HERE, rel)

    e1 = [r for r in records if r["encoding"] == "enc1"
          and "proof" in r.get("kissat", {}) and "proof" in r.get("cadical", {})
          and os.path.exists(p(r["kissat"]["proof"])) and os.path.exists(p(r["cadical"]["proof"]))
          and r["cadical"]["proof_bytes"] <= LEAN_MAX_BYTES]
    if len(e1) < 2:
        return []

    def rejected(cmd):
        rc, out, _, _, _ = run(cmd)
        return rc != 0 and "s VERIFIED" not in out.splitlines()

    a, b = e1[0], e1[1]
    va, vb = (",".join(map(str, r["m"])) for r in (a, b))
    res = [("Lean LRAT check: proof of (%s) against the CNF of (%s)" % (va, vb),
            rejected(LEAN + [p(b["cnf"]), p(a["cadical"]["proof"])])),
           ("drat_fwd: proof of (%s) against the CNF of (%s)" % (va, vb),
            rejected([DRAT_FWD, p(b["cnf"]), p(a["kissat"]["proof"])]))]
    for key, tool, name in (("cadical", LEAN, "Lean LRAT check"),
                            ("kissat", [DRAT_FWD], "drat_fwd")):
        src = p(b[key]["proof"])
        cut = src + ".truncated"
        with open(src, "rb") as f:
            data = f.read()
        with open(cut, "wb") as f:
            f.write(data[:2 * len(data) // 3])
        res.append(("%s: first two thirds of the proof of (%s)" % (name, vb),
                    rejected(tool + [p(b["cnf"]), cut])))
        os.remove(cut)
    return res


def ordered(recmap):
    return sorted(recmap.values(),
                  key=lambda r: (len(r["m"]), r["product"], r["m"], r["encoding"]))


def write_outputs(records, meta):
    with open(os.path.join(HERE, "certificates.json"), "w") as f:
        json.dump({"meta": meta, "records": records}, f, indent=1, sort_keys=True)
        f.write("\n")
    lines = ["# Certificates", "",
             "Generated by make_certs.py.  Times are CPU seconds of the child process.",
             "sha256 values are abbreviated to 16 hex digits here; the full values are in",
             "certificates.json and SHA256SUMS.", ""]
    for k in sorted(meta):
        lines.append("- %s: %s" % (k, meta[k]))
    lines += ["",
              "| encoding | vector | vars | clauses | CNF sha256 | kissat | kissat s | DRAT bytes | DRAT sha256 | drat_fwd | drat_fwd s | cadical | cadical s | LRAT bytes | LRAT sha256 | Lean LRAT check | check s |",
              "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in records:
        k = r.get("kissat", {})
        d = k.get("drat_fwd", {})
        c = r.get("cadical", {})
        le = r.get("lean", {})
        lines.append("| %s | (%s) | %d | %d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            r["encoding"], ",".join(map(str, r["m"])), r["cnf_vars"], r["cnf_clauses"],
            r["cnf_sha256"][:16],
            k.get("status", "-"), k.get("cpu_s", "-"), k.get("proof_bytes", "-"),
            k.get("proof_sha256", "-")[:16], d.get("verdict", "-"), d.get("cpu_s", "-"),
            c.get("status", "-"), c.get("cpu_s", "-"), c.get("proof_bytes", "-"),
            c.get("proof_sha256", "-")[:16],
            le.get("verdict", "-"), le.get("cpu_s", "-")))
    with open(os.path.join(HERE, "CERTIFICATES.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    sums, big = [], []
    for r in records:
        sums.append((r["cnf_sha256"], r["cnf"]))
        for key in ("kissat", "cadical"):
            if "proof" in r.get(key, {}):
                sums.append((r[key]["proof_sha256"], r[key]["proof"]))
                if r[key]["proof_bytes"] > LIMIT:
                    big.append(r[key]["proof"])
    with open(os.path.join(HERE, "SHA256SUMS"), "w") as f:
        for h, p in sums:
            f.write("%s  %s\n" % (h, p))
    with open(os.path.join(HERE, ".gitignore"), "w") as f:
        f.write("# written by make_certs.py\n__pycache__/\n/bin/\n")
        f.write("# proof files over 30 MB: not in the repository, regenerate with make_certs.py\n")
        for p in big:
            f.write("/%s\n" % p)


def certified(r):
    k = r.get("kissat")
    if r["encoding"] == "enc1" and (k is None or k.get("status") != "UNSATISFIABLE"
                                    or k.get("drat_fwd", {}).get("verdict") != "VERIFIED"):
        return False
    return (r.get("cadical", {}).get("status") == "UNSATISFIABLE"
            and r.get("lean", {}).get("verdict", "").startswith("VERIFIED"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", choices=["enc1", "enc2"], default=None)
    ap.add_argument("--vectors", default=None)
    ap.add_argument("--stages", default="kissat,cadical")
    ap.add_argument("--merge", action="store_true")
    ap.add_argument("--presplit", type=int, default=0)
    ap.add_argument("--time-budget", type=int, default=0)
    ap.add_argument("--enc2-timeout", type=int, default=780)
    ap.add_argument("--lean-max-bytes", type=int, default=LEAN_MAX_BYTES)
    a = ap.parse_args()
    if not os.environ.get("CERTS_ALLOW_LARGE_LEAN"):
        a.lean_max_bytes = min(a.lean_max_bytes, 40 * 10 ** 6)  # memory guard
    stages = set(a.stages.split(","))
    try:
        os.nice(19)
    except OSError:
        pass
    vecs = VECTORS
    if a.vectors:
        vecs = [tuple(int(x) for x in v.split(",")) for v in a.vectors.split(";")]
    for d in ("cnf", "proofs", "bin"):
        os.makedirs(os.path.join(HERE, d), exist_ok=True)
    subprocess.run(["cc", "-O2", "-o", DRAT_FWD, os.path.join(HERE, "drat_fwd.c")],
                   check=True)
    recmap, meta = {}, {}
    cj = os.path.join(HERE, "certificates.json")
    if a.merge and os.path.exists(cj):
        with open(cj) as f:
            d = json.load(f)
        meta = d.get("meta", {})
        for r in d.get("records", []):
            recmap[(r["encoding"], tuple(r["m"]))] = r
    meta.update({
        "kissat": first_line(["kissat", "--version"]),
        "cadical": first_line(["cadical", "--version"]),
        "lean": first_line(["lean", "+" + LEAN_TOOLCHAIN, "--version"]),
        "lrat checker": "Std.Tactic.BVDecide.LRAT.check (Lean standard library), "
                        "after Lean.Meta.Tactic.BVDecide.LRAT.trim; driver check_lrat.lean",
        "drat checker": "drat_fwd.c of this directory (forward RUP/RAT, not an established "
                        "tool); drat-trim, dpr-trim, cake_lpr, lrat-check, gratchk are not "
                        "installed and are not Homebrew formulas",
        "drat_fwd source sha256": sha256(os.path.join(HERE, "drat_fwd.c")),
        "check_lrat.lean sha256": sha256(os.path.join(HERE, "check_lrat.lean")),
        "lean-max-bytes": a.lean_max_bytes,
        "python": platform.python_version(),
        "machine": "%s %s" % (platform.system(), platform.machine()),
        "date": time.strftime("%Y-%m-%d"),
        "enc1 source sha256": sha256(os.path.join(SATLAB, "sat_valid_system.py")),
        "enc2 source sha256": sha256(os.path.join(HERE, "valid2.py")),
    })
    done = []
    for ms in vecs:
        tag = "_".join(map(str, ms))
        P = 1
        for k in ms:
            P *= k
        items = []
        if a.only != "enc2":
            B = max(1, (P - 1).bit_length())
            cnf = os.path.join(HERE, "cnf", "enc1_%s.cnf" % tag)
            S1.EXTRA_RULES, S1.BASE, S1.TIES = {}, None, []
            S1.build_cnf(ms, B, 0, cnf)
            items.append(({"encoding": "enc1", "m": list(ms), "product": P,
                           "rank_bits": B, "root_site": 0}, cnf, "enc1_%s" % tag, True, 0))
        if a.only != "enc1":
            for root, acyc in ENC2_RUNS.get(ms, ENC2_DEFAULT):
                stem = "enc2_%s_%s_%s" % (tag, root, acyc)
                cnf = os.path.join(HERE, "cnf", stem + ".cnf")
                nv, clauses, _ = valid2.encode(ms, root, acyc)
                valid2.write_dimacs(cnf, nv, clauses)
                items.append(({"encoding": "enc2 %s/%s" % (root, acyc), "m": list(ms),
                               "product": P, "root": root, "acyc": acyc},
                              cnf, stem, False, a.enc2_timeout))
        for rec, cnf, stem, with_kissat, timeout in items:
            key = (rec["encoding"], ms)
            certify(rec, recmap.get(key), cnf, stem, with_kissat, timeout, a, stages)
            recmap[key] = rec
            done.append(rec)
            write_outputs(ordered(recmap), meta)
            print(json.dumps(rec, sort_keys=True)[:1500], flush=True)
    neg = negative_controls(ordered(recmap))
    if neg:
        meta["negative controls"] = "; ".join(
            "%s: %s" % (d, "rejected" if ok else "ACCEPTED") for d, ok in neg)
    meta["largest resident set size of a child process in the last run (MB)"] = round(
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e6)
    write_outputs(ordered(recmap), meta)
    print(meta.get("negative controls", "negative controls: not run"))
    bad = [r for r in done if not certified(r)]
    for r in done:
        print("%-14s (%s)  %s" % (r["encoding"], ",".join(map(str, r["m"])),
                                  "certified" if certified(r) else "NOT certified: " + json.dumps(
                                      {k: (r.get(k, {}).get("status") or r.get(k, {}).get("verdict"))
                                       for k in ("kissat", "cadical", "lean")})))
    print("%d items, %d not certified, negative controls %s, max child RSS %s MB" % (
        len(done), len(bad), "ok" if all(ok for _, ok in neg) else "FAILED",
        meta["largest resident set size of a child process in the last run (MB)"]))
    rejected = [r for r in done
                if "SATISFIABLE" in (r.get("kissat", {}).get("status"),
                                     r.get("cadical", {}).get("status"))
                or r.get("kissat", {}).get("drat_fwd", {}).get("verdict") == "NOT VERIFIED"
                or r.get("lean", {}).get("verdict", "").startswith("NOT VERIFIED")]
    if rejected or not all(ok for _, ok in neg):
        return 2
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
