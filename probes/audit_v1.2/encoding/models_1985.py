#!/usr/bin/env python3
"""The systems of the paper under the daemon of the 1985 seminar report.

Report, p. 67: a configuration in which k processors are able to move "can
be followed by 2^k - 1 different configurations, since any subset of the
moves might be made", with five properties and no connectedness requirement
(p. 70).  The paper's model is the central daemon: one privileged processor
moves in each step.

For a rule family the script decides, by exact computation on all
configurations:
  central, with connectedness     common.classify(...)["connected"]
  central, without connectedness  common.classify(...)["relaxed"]
  subset moves (1985)             no sink, and every directed cycle of the
                                  graph of subset moves consists of
                                  configurations with exactly one privileged
                                  processor and moves every processor.
The last criterion is equivalent to the five properties of the report for
some choice of the good configurations: a cycle cannot contain a bad
configuration by property (4), a good configuration has one privileged
processor by (2), and (5) is fairness of every cycle; conversely the
configurations on cycles form an admissible good set.

Systems: the stored witnesses of docs/verify_witnesses.py (n4opt, n4, n5,
n6, n7, n8), the two JSON witnesses at n = 9 and n = 10, Dijkstra's 3-state
system for n = 3..8, and the system on (2,2,2,2) with two good cycles of 8
configurations.  When a system is not valid under subset moves, a shortest
closed walk of subset moves through a configuration with two or more
privileged processors is printed.

Usage:
  python3 probes/audit_v1.2/encoding/models_1985.py
"""
import os
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import common as C  # noqa: E402


def subset_graph(ms, rules):
    """{c: (privileged list, [(set of movers, successor), ...])}"""
    g = {}
    for c in C.all_configs(ms):
        en = C.privileged(ms, rules, c)
        k = len(en)
        succ = []
        for mask in range(1, 1 << k):
            d = list(c)
            movers = []
            for j in range(k):
                if mask >> j & 1:
                    d[en[j][0]] = en[j][1]
                    movers.append(en[j][0])
            succ.append((tuple(movers), tuple(d)))
        g[c] = (en, succ)
    return g


def check_subset(ms, rules):
    n = len(ms)
    sg = subset_graph(ms, rules)
    if any(len(en) == 0 for en, s in sg.values()):
        return {"sink": True, "valid": False}
    adj = {c: [d for _, d in s] for c, (en, s) in sg.items()}
    comps = [comp for comp in C.strong_components(adj) if len(comp) > 1]
    bad = [comp for comp in comps if any(len(sg[c][0]) != 1 for c in comp)]
    fair = True
    for comp in comps:
        if all(len(sg[c][0]) == 1 for c in comp):
            if len({sg[c][0][0][0] for c in comp}) != n:
                fair = False
    res = {"sink": False, "components_with_a_cycle": len(comps),
           "of_which_with_several_privileged": len(bad), "valid": not bad and fair}
    if bad:
        # shortest closed walk through a configuration with >= 2 privileged processors
        best = None
        for comp in bad:
            cs = set(comp)
            for c in comp:
                if len(sg[c][0]) < 2:
                    continue
                dist = {c: 0}
                prev = {}
                q = deque([c])
                found = None
                while q and found is None:
                    v = q.popleft()
                    if best is not None and dist[v] + 1 >= len(best):
                        break
                    for mv, d in sg[v][1]:
                        if d == c:
                            found = (v, mv)
                            break
                        if d in cs and d not in dist:
                            dist[d] = dist[v] + 1
                            prev[d] = (v, mv)
                            q.append(d)
                if found is not None:
                    walk = [(found[0], found[1])]
                    v = found[0]
                    while v != c:
                        v, mv = prev[v]
                        walk.append((v, mv))
                    walk.reverse()
                    if best is None or len(walk) < len(best):
                        best = walk
                if best is not None and len(best) == 2:
                    break
            if best is not None and len(best) == 2:
                break
        res["closed_walk"] = " -> ".join(
            "%s [moves %s]" % ("".join(map(str, v)), ",".join(map(str, mv))) for v, mv in best)
    return res


def dijkstra3(n):
    """Dijkstra's 3-state system as printed in the 1985 report, p. 68."""
    ms = (3,) * n
    rules = {}
    for i in range(n):
        for a in range(3):
            for x in range(3):
                for b in range(3):
                    if i == 0:
                        y = (x - 1) % 3 if (x + 1) % 3 == b else x
                    elif i == n - 1:
                        y = (a + 1) % 3 if a == b else x
                    else:
                        y = (x + 1) % 3 if ((x + 1) % 3 == a or (x + 1) % 3 == b) else x
                    rules[(i, a, x, b)] = y
    return ms, rules


def gray_two_cycles():
    """(2,2,2,2): the cycle 0000, 1000, 1100, 1110, 1111, 0111, 0011, 0001 with
    movers 0, 1, 2, 3, 0, 1, 2, 3; every entry not fixed by the cycle is 'stay'."""
    n = 4
    ms = (2,) * n
    rules = {(i, a, x, b): x for i in range(n) for a in range(2) for x in range(2) for b in range(2)}
    c = [0] * n
    for t in range(2 * n):
        i = t % n
        rules[(i, c[i - 1], c[i], c[(i + 1) % n])] = 1 - c[i]
        c[i] ^= 1
    return ms, rules


def main():
    print("models_1985.py   python %s" % sys.version.split()[0])
    items = []
    for name in ("n4opt", "n4", "n5", "n6", "n7", "n8"):
        ms, rules = C.load_stored_witness(name)
        items.append(("witness_%s" % name, ms, rules))
    for fn in ("witness_n9_p7776.json", "witness_n10_p23328.json"):
        ms, rules, d = C.load_json_witness(fn)
        items.append((fn, ms, rules))
    items.append(("two 8-cycles on (2,2,2,2)",) + gray_two_cycles())
    for n in range(3, 9):
        items.append(("Dijkstra 3-state, n=%d" % n,) + dijkstra3(n))
    for name, ms, rules in items:
        t0 = time.time()
        res = C.classify(ms, rules)
        line = "%-28s m=%s product %d | central daemon: valid with connectedness=%s, without=%s, cycle lengths %s" % (
            name, ",".join(map(str, ms)), C.product(ms), res["connected"], res["relaxed"],
            sorted(c["len"] for c in res["cycles"])[:4])
        sub = check_subset(ms, rules)
        line += " | subset moves (1985): valid=%s" % sub["valid"]
        if "closed_walk" in sub:
            line += "; closed walk: %s -> (start)" % sub["closed_walk"]
        print(line + "   [%.0f s]" % (time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
