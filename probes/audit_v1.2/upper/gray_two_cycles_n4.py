#!/usr/bin/env python3
"""Rule tables on the state vector (2,2,2,2) whose 16 configurations split into
two disjoint cycles of 8 configurations.

Background.  The 1985 seminar notes (Haddad and Knuth, STAN-CS-85-1055) drop
Dijkstra's requirement that every good configuration be reachable from every
other one (p. 70).  For n = 4 they give the cycle

    0000 -> 1000 -> 1100 -> 1110 -> 1111 -> 0111 -> 0011 -> 0001 -> 0000

and suggest that the other eight configurations form a second cycle (p. 71).
This script checks that suggestion by an exact enumeration.

What it does.
 1. It enumerates every rule table on (2,2,2,2) in which each of the 16
    configurations has exactly one privileged processor, and sorts the tables
    by the cycle structure of the move graph.
 2. For the tables that consist of two cycles of 8 configurations in which
    every processor moves, it runs
      - its own check of the relaxed convention (function `relaxed_ok`),
      - `verify_relaxed` of docs/m5rel/relaxed_verifier.py,
      - `verify_system` of docs/verifier.py (the connected convention).
 3. It selects the table whose cycle through 0000 is the cycle of the notes
    and compares it with the stored file gray_two_cycles_n4.json
    (`--write` writes that file).

Run from the repository root (Python 3 standard library):

    python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py

Exit status 0 means: every check passed and the stored file is the selected
table.
"""
import collections
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
STORED = os.path.join(HERE, "gray_two_cycles_n4.json")

# docs/m5rel/relaxed_verifier.py imports `verifier`; both directories go on
# the path here, so that the import does not depend on that file's own paths.
sys.path.insert(0, os.path.join(ROOT, "docs", "m5rel"))
sys.path.insert(0, os.path.join(ROOT, "docs"))
import verifier as V            # noqa: E402  (docs/verifier.py)
import relaxed_verifier as RV   # noqa: E402  (docs/m5rel/relaxed_verifier.py)

N = 4
MS = [2] * N
CONFIGS = list(itertools.product(range(2), repeat=N))
NOTES_CYCLE = ["0000", "1000", "1100", "1110", "1111", "0111", "0011", "0001"]


def triple(c, i):
    return (c[(i - 1) % N], c[i], c[(i + 1) % N])


def enumerate_tables():
    """All tables (one dict per processor: triple -> 1 for flip, 0 for stay)
    with exactly one privileged processor at every configuration."""
    sols = []
    x = [dict() for _ in range(N)]

    def rec(k):
        if k == len(CONFIGS):
            sols.append([dict(d) for d in x])
            return
        c = CONFIGS[k]
        ts = [triple(c, i) for i in range(N)]
        for i in range(N):
            if x[i].get(ts[i], 1) != 1:
                continue
            if any(x[j].get(ts[j], 0) != 0 for j in range(N) if j != i):
                continue
            added = []
            for j in range(N):
                if ts[j] not in x[j]:
                    x[j][ts[j]] = 1 if j == i else 0
                    added.append(j)
            rec(k + 1)
            for j in added:
                del x[j][ts[j]]

    rec(0)
    return sols


def move_graph(tab):
    succ, mover = {}, {}
    for c in CONFIGS:
        priv = [i for i in range(N) if tab[i][triple(c, i)] == 1]
        assert len(priv) == 1
        i = priv[0]
        d = list(c)
        d[i] ^= 1
        succ[c], mover[c] = tuple(d), i
    return succ, mover


def cycles_of(succ):
    seen, cycles = set(), []
    for c in CONFIGS:
        if c in seen:
            continue
        path, pos = [], {}
        v = c
        while v not in seen and v not in pos:
            pos[v] = len(path)
            path.append(v)
            v = succ[v]
        if v in pos:
            cycles.append(path[pos[v]:])
        seen.update(path)
    return cycles


def relaxed_ok(tab):
    """Own check of the relaxed convention for a table of this family: every
    configuration has exactly one privileged processor (liveness and mutual
    exclusion), every configuration lies on a cycle (so all 16 are good, the
    good set is closed and no bad configuration exists), and every processor
    moves on every cycle (fairness)."""
    succ, mover = move_graph(tab)
    cycles = cycles_of(succ)
    on_cycle = set(c for cy in cycles for c in cy)
    fair = all(set(mover[c] for c in cy) == set(range(N)) for cy in cycles)
    return len(on_cycle) == len(CONFIGS) and fair, cycles, mover


def fs_of(tab):
    def mk(i):
        return lambda L, S, R: (1 - S) if tab[i][(L, S, R)] == 1 else S
    return [mk(i) for i in range(N)]


def word(c):
    return "".join(map(str, c))


def as_record(tab):
    ok, cycles, mover = relaxed_ok(tab)
    cycles = sorted(cycles, key=lambda cy: min(cy))
    out = []
    for cy in cycles:
        k = cy.index(min(cy))
        cy = cy[k:] + cy[:k]
        out.append({"configurations": [word(c) for c in cy],
                    "movers": [mover[c] for c in cy]})
    rules = []
    for i in range(N):
        rules.append({"%d,%d,%d" % t: ((1 - t[1]) if tab[i][t] == 1 else t[1])
                      for t in sorted(tab[i])})
    return {
        "ms": MS,
        "product": 16,
        "rules": rules,
        "rules_format": "rules[i] maps 'left,own,right' to the new value of P_i",
        "cycles": out,
        "convention": "relaxed (two disjoint cycles); not valid in the "
                      "connected model",
        "source": "Haddad and Knuth, STAN-CS-85-1055 (1985), pp. 70-71; "
                  "table selected by gray_two_cycles_n4.py",
    }


def main():
    failures = 0
    tables = enumerate_tables()
    print("rule tables on (2,2,2,2) with exactly one privileged processor at "
          "every configuration: %d" % len(tables))

    hist = collections.Counter()
    two8 = []
    for tab in tables:
        succ, mover = move_graph(tab)
        cycles = cycles_of(succ)
        sig = tuple(sorted(
            (len(cy), set(mover[c] for c in cy) == set(range(N)))
            for cy in cycles))
        hist[sig] += 1
        if sig == ((8, True), (8, True)):
            two8.append(tab)
    print("cycle structure of the move graph "
          "(length, every processor moves) -> number of tables:")
    for sig, k in sorted(hist.items()):
        print("   %s  %d" % (list(sig), k))
    print("tables with two cycles of 8 configurations: %d" % len(two8))

    own = rel = conn = 0
    for tab in two8:
        if relaxed_ok(tab)[0]:
            own += 1
        r = RV.verify_relaxed(MS, fs_of(tab))
        if r.get("valid") and r.get("n_cycles") == 2:
            rel += 1
        if V.verify_system(MS, fs_of(tab))["valid"]:
            conn += 1
    print("  accepted by the own check of the relaxed convention: %d" % own)
    print("  accepted by verify_relaxed with two cycles "
          "(docs/m5rel/relaxed_verifier.py): %d" % rel)
    print("  accepted by verify_system (docs/verifier.py, connected "
          "convention): %d" % conn)
    if not (own == rel == len(two8) and conn == 0):
        failures += 1

    conn_all = sum(1 for tab in tables
                   if V.verify_system(MS, fs_of(tab))["valid"])
    print("tables of the whole family accepted by verify_system: %d" % conn_all)
    if conn_all != 0:
        failures += 1

    chosen = [tab for tab in two8
              if any(c["configurations"] == NOTES_CYCLE
                     for c in as_record(tab)["cycles"])]
    print("tables whose cycle through 0000 is the cycle of the 1985 notes: %d"
          % len(chosen))
    if len(chosen) != 1:
        print("FAIL: expected one such table")
        return 1
    rec = as_record(chosen[0])
    print("selected table (processor: triples (left,own,right) at which it "
          "changes its value):")
    for i in range(N):
        print("   P%d: %s" % (i, sorted(t for t, v in chosen[0][i].items()
                                        if v == 1)))
    for cy in rec["cycles"]:
        print("   cycle:  %s" % " ".join(cy["configurations"]))
        print("   movers: %s" % " ".join(map(str, cy["movers"])))

    if "--write" in sys.argv[1:]:
        with open(STORED, "w") as f:
            json.dump(rec, f, indent=1)
            f.write("\n")
        print("wrote gray_two_cycles_n4.json")
    else:
        try:
            stored = json.load(open(STORED))
        except OSError:
            print("FAIL: gray_two_cycles_n4.json is missing")
            return 1
        same = stored == rec
        print("stored file gray_two_cycles_n4.json equals the selected "
              "table: %s" % same)
        if not same:
            failures += 1
        # Re-check the stored table itself, read back from the file.
        tab = [{tuple(map(int, k.split(","))): (1 if v != int(k.split(",")[1]) else 0)
                for k, v in stored["rules"][i].items()} for i in range(N)]
        r = RV.verify_relaxed(MS, fs_of(tab))
        v = V.verify_system(MS, fs_of(tab))
        print("stored table: verify_relaxed valid=%s with %s cycles of "
              "lengths %s; verify_system valid=%s"
              % (r.get("valid"), r.get("n_cycles"),
                 [c["len"] for c in r.get("cycles", [])], v["valid"]))
        if not (r.get("valid") and r.get("n_cycles") == 2
                and not v["valid"]):
            failures += 1

    print("RESULT: %s" % ("PASS" if failures == 0 else "FAIL"))
    return failures


if __name__ == "__main__":
    sys.exit(main())
