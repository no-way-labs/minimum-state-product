#!/usr/bin/env python3
"""The all-binary state vector (2, ..., 2): three exact computations.

part enum    n = 4, 5, 6.  Enumeration without a solver and without a cap on
             the cycle length.  A valid system (with or without the
             connectedness property) has a good cycle; after a relabelling of
             the two states of each site that cycle passes through 0^n.  The
             program enumerates every simple directed cycle through 0^n in
             the n-cube that (i) moves every site and (ii) has a single-valued
             dictionary when each configuration of the cycle is given exactly
             one privileged site, its mover.  For each such cycle it
             enumerates every completion of the dictionary to a full rule
             family and classifies the family with common.classify.

part forced  n = 4, ..., 12.  The construction in the proof of the
             proposition on all-binary rings: the cycle A_0 .. A_{n-1},
             B_0 .. B_{n-1} with A_k = 1^k 0^{n-k}, B_k = 0^k 1^{n-k} and
             mover k; its dictionary (6 of the 8 entries of each site, closed
             under complementation of the three arguments); the closed walk
             from (0, 1^{n-2}, 0) with movers 1, ..., n-3, 0, n-1, n-2, twice,
             each move a move entry of the dictionary; the walk avoids the
             cycle; for n >= 5 its second configuration has two sites that
             are privileged by move entries.

part sat     n = 4, ..., 10.  sat_valid_system.decide at full rank width
             (complete encoding) with kissat on (2, ..., 2); controls on
             (2,2,2) and (2,2,2,3), where valid systems exist.

Usage (kissat on PATH for part sat):
  python3 probes/audit_v1.2/encoding/all_binary.py enum forced sat
"""
import itertools
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402


def cycles_through_zero(n):
    """All simple cycles through 0^n with a single-valued dictionary and every
    site moving.  Each is returned once for each direction of travel in which
    it is consistent: (configurations, movers, dictionary)."""
    start = (0,) * n
    res = []
    det = {}
    path = [start]
    movers = []
    onpath = {start}

    def record(c, mover, trail):
        for i in range(n):
            key = (i, c[i - 1], c[i], c[(i + 1) % n])
            val = 1 if i == mover else 0
            old = det.get(key)
            if old is None:
                det[key] = val
                trail.append(key)
            elif old != val:
                return False
        return True

    def dfs(c):
        for i in range(n):
            trail = []
            if record(c, i, trail):
                d = c[:i] + (1 - c[i],) + c[i + 1:]
                if d == start:
                    if len(set(movers + [i])) == n:
                        res.append((list(path), movers + [i], dict(det)))
                elif d not in onpath:
                    path.append(d)
                    onpath.add(d)
                    movers.append(i)
                    dfs(d)
                    path.pop()
                    onpath.discard(d)
                    movers.pop()
            for key in trail:
                del det[key]

    dfs(start)
    return res


def part_enum():
    for n in (4, 5, 6):
        t0 = time.time()
        cyc = cycles_through_zero(n)
        lens = Counter(len(p) for p, mv, det in cyc)
        ndet = Counter(len(det) for p, mv, det in cyc)
        steps = set()
        for p, mv, det in cyc:
            steps.add(tuple(sorted({(mv[(k + 1) % len(mv)] - mv[k]) % n for k in range(len(mv))})))
        allkeys = [(i, a, x, b) for i in range(n) for a in range(2) for x in range(2) for b in range(2)]
        ntot = nconn = nrel = 0
        rel_lengths = Counter()
        for p, mv, det in cyc:
            free = [k for k in allkeys if k not in det]
            for bits in itertools.product((0, 1), repeat=len(free)):
                rules = {k: k[2] ^ v for k, v in det.items()}
                for k, b in zip(free, bits):
                    rules[k] = k[2] ^ b
                res = C.classify((2,) * n, rules)
                ntot += 1
                nconn += res["connected"]
                if res["relaxed"]:
                    nrel += 1
                    rel_lengths[tuple(sorted(c["len"] for c in res["cycles"]))] += 1
        print("[enum] n=%d: cycles through 0^n with a single-valued dictionary and all sites moving: %d; "
              "lengths %s; dictionary entries fixed per cycle %s of %d; mover step sets (mod n) %s"
              % (n, len(cyc), dict(lens), dict(ndet), 8 * n, sorted(steps)))
        print("[enum] n=%d: completions classified %d; valid with connectedness %d; valid without "
              "connectedness %d %s   [%.0f s]"
              % (n, ntot, nconn, nrel, dict(rel_lengths), time.time() - t0), flush=True)


def part_forced():
    for n in range(4, 13):
        det = {}

        def rec(c, mover):
            for i in range(n):
                key = (i, c[i - 1], c[i], c[(i + 1) % n])
                val = 1 if i == mover else 0
                assert det.get(key, val) == val, "dictionary not single valued"
                det[key] = val

        good = []
        for k in range(n):
            c = tuple([1] * k + [0] * (n - k))
            rec(c, k)
            good.append(c)
        for k in range(n):
            c = tuple([0] * k + [1] * (n - k))
            rec(c, k)
            good.append(c)
        # the cycle is closed: flipping site k at the k-th configuration gives the next one
        for t, c in enumerate(good):
            k = t % n
            assert c[:k] + (1 - c[k],) + c[k + 1:] == good[(t + 1) % (2 * n)]
        per_site = Counter(i for (i, a, x, b) in det)
        compl = all(det.get((i, 1 - a, 1 - x, 1 - b)) == v for (i, a, x, b), v in det.items())
        c = tuple([0] + [1] * (n - 2) + [0])
        start = c
        order = list(range(1, n - 2)) + [0, n - 1, n - 2]
        seen = []
        all_move_entries = True
        priv_at = []
        for rep in range(2):
            for mv in order:
                fe = [i for i in range(n) if det.get((i, c[i - 1], c[i], c[(i + 1) % n])) == 1]
                priv_at.append(("".join(map(str, c)), fe))
                if mv not in fe:
                    all_move_entries = False
                seen.append(c)
                c = c[:mv] + (1 - c[mv],) + c[mv + 1:]
        closed = c == start
        distinct = len(set(seen)) == 2 * n
        off_cycle = not (set(seen) & set(good))
        print("[forced] n=%d: dictionary entries %d (per site %s), closed under complementation %s; walk of "
              "%d moves: every move a move entry %s, closed %s, configurations distinct %s, none on the "
              "cycle %s; second configuration %s has privileged sites %s by move entries"
              % (n, len(det), sorted(set(per_site.values())), compl, len(seen), all_move_entries, closed,
                 distinct, off_cycle, priv_at[1][0], priv_at[1][1]))
        assert all_move_entries and closed and distinct and off_cycle and compl
        assert len(det) == 6 * n and (n == 4 or len(priv_at[1][1]) >= 2)


def part_sat():
    sys.path.insert(0, C.SATLAB)
    import sat_valid_system as S
    print("[sat] kissat %s" % C.solver_version("kissat"))
    with C.tmpdir() as tmp:
        runs = [("control", (2, 2, 2)), ("control", (2, 2, 2, 3))]
        runs += [("all-binary", (2,) * n) for n in range(4, 11)]
        for kind, ms in runs:
            cnf = os.path.join(tmp, "ab_%s.cnf" % "_".join(map(str, ms)))
            S.EXTRA_RULES, S.BASE, S.TIES = {}, None, []
            r = S.decide(ms, None, 0, 840, cnf, True, "kissat")
            sha = C.sha256_file(cnf)[:16]
            os.remove(cnf)
            extra = ""
            if r["status"].startswith("SAT"):
                rules = {tuple(int(t) for t in k.split(",")): v for k, v in r["rules"].items()}
                extra = " verify=%s independent classify connected=%s cycle length %s" % (
                    r.get("verified"), C.classify(ms, rules)["connected"], r.get("cycle_length"))
            print("[sat] %-10s n=%-2d %-21s product %-5d rank bits %-2d complete=%s vars %d clauses %d "
                  "cnf sha256[:16] %s  %s  %.1f s%s"
                  % (kind, len(ms), ",".join(map(str, ms)), C.product(ms), r["bits"], r["complete"],
                     r["vars"], r["clauses"], sha, r["status"], r["solve_s"], extra), flush=True)


if __name__ == "__main__":
    print("all_binary.py   python %s" % sys.version.split()[0])
    for p in sys.argv[1:]:
        t0 = time.time()
        globals()["part_" + p]()
        print("--- part %s done in %.0f s" % (p, time.time() - t0), flush=True)
