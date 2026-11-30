#!/usr/bin/env python3
"""Verify the two valid systems reported in the v1.1 correction.

Systems (paths relative to the repository root):
  witnesses/witness_n9_p7776.json     n = 9,  product 7776
  witnesses/witness_n10_p23328.json   n = 10, product 23328

For each system the script
  1. loads the state vector and the rule tables and checks that every table
     is total (one entry per triple (left, self, right)) with outputs in
     range;
  2. runs the v1.0 verifier docs/verify_witnesses.py, which is unchanged;
  3. runs the independent graph verifier sat_valid_system.verify;
  4. walks the good cycle and reports its length, the number of firings per
     site, the number of bad configurations and the longest bad path (the
     longest path, counted in moves, in the digraph of moves between bad
     configurations);
  5. builds the forced-NG digraph from the rule entries visited on the good
     cycle only and checks that its sink kernel is empty.

Step 5 follows the definition of the Axis C detector in the companion note.  NG is
the set of configurations that are not on the cycle.  detOf maps (site,
left, self, right) to the next value of that site, read off every cycle
configuration for every site, moves and stays alike.  There is an edge
c -> c' when some site p has a detOf entry for its local triple at c whose
value differs from c_p, and applying it gives c' in NG.  The sink kernel is
what remains after repeatedly deleting the vertices that have no out-edge
into the current set.

The values stated in the paper are repeated in EXPECTED below; a mismatch
with a computed value counts as a failure.

Standard library only.  Exit status 0 if every check passes, 1 otherwise.

Usage:  python3 probes/satlab/verify_new_witnesses.py
"""
import importlib.util
import itertools
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
V10_VERIFIER = os.path.join(ROOT, "docs", "verify_witnesses.py")

sys.path.insert(0, HERE)
import sat_valid_system as S  # noqa: E402

WITNESSES = ["witness_n9_p7776.json", "witness_n10_p23328.json"]

EXPECTED = {
    "witness_n9_p7776.json": {
        "state vector": (2, 2, 3, 4, 3, 3, 3, 3, 2),
        "product": 7776,
        "good cycle length": 64,
        "firings per site": [2, 6, 14, 16, 6, 6, 7, 5, 2],
        "bad configurations": 7712,
        "longest bad path": 125,
    },
    "witness_n10_p23328.json": {
        "state vector": (2, 2, 3, 4, 3, 3, 3, 3, 3, 2),
        "product": 23328,
        "good cycle length": 71,
        "firings per site": [2, 6, 14, 16, 6, 6, 9, 7, 3, 2],
    },
}


class CheckError(Exception):
    pass


def load_v10_verifier():
    spec = importlib.util.spec_from_file_location("verify_witnesses_v10",
                                                  V10_VERIFIER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def no_duplicate_keys(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise CheckError("duplicate JSON key %r" % (k,))
        d[k] = v
    return d


def load_witness(path):
    with open(path) as f:
        d = json.load(f, object_pairs_hook=no_duplicate_keys)
    ms = tuple(d["ms"])
    tables = []
    for i, t in enumerate(d["rules"]):
        table = {}
        for k, y in t.items():
            key = tuple(int(s) for s in k.split(","))
            if ",".join(map(str, key)) != k or len(key) != 3:
                raise CheckError("site %d: malformed rule key %r" % (i, k))
            table[key] = y
        tables.append(table)
    return d, ms, tables


def check_tables(ms, tables):
    """Totality and range of the rule tables.  Returns the number of entries."""
    n = len(ms)
    if n < 3 or any(type(m) is not int or m < 2 for m in ms):
        raise CheckError("bad state vector %r" % (ms,))
    if len(tables) != n:
        raise CheckError("%d rule tables for %d sites" % (len(tables), n))
    entries = 0
    for i in range(n):
        want = set(itertools.product(range(ms[i - 1]), range(ms[i]),
                                     range(ms[(i + 1) % n])))
        if set(tables[i]) != want:
            raise CheckError("site %d: rule table is not total" % i)
        for key, y in tables[i].items():
            if type(y) is not int or not 0 <= y < ms[i]:
                raise CheckError("site %d: output %r at %r is out of range"
                                 % (i, y, key))
        entries += len(want)
    return entries


def privileged(ms, tables, c):
    n = len(ms)
    return [i for i in range(n)
            if tables[i][(c[i - 1], c[i], c[(i + 1) % n])] != c[i]]


def fire(ms, tables, c, i):
    n = len(ms)
    return c[:i] + (tables[i][(c[i - 1], c[i], c[(i + 1) % n])],) + c[i + 1:]


def walk_cycle(ms, tables, start):
    """The cycle through `start`, as a list of (configuration, mover)."""
    out = []
    c = start
    for _ in range(math.prod(ms)):
        ps = privileged(ms, tables, c)
        if len(ps) != 1:
            raise CheckError("%s, reached from cycle_start, has %d privileged "
                             "sites" % (c, len(ps)))
        out.append((c, ps[0]))
        c = fire(ms, tables, c, ps[0])
        if c == start:
            return out
    raise CheckError("cycle_start is not on a cycle")


def longest_bad_path(ms, tables, bad):
    """Longest path, counted in moves, in the digraph of moves between bad
    configurations.  Fails if that digraph has a directed cycle."""
    succ = {}
    preds = {c: [] for c in bad}
    for c in bad:
        s = [d for d in (fire(ms, tables, c, i)
                         for i in privileged(ms, tables, c)) if d in bad]
        succ[c] = s
        for d in s:
            preds[d].append(c)
    out = {c: len(s) for c, s in succ.items()}
    depth = {c: 0 for c in bad}
    stack = [c for c in bad if out[c] == 0]
    done = 0
    while stack:
        c = stack.pop()
        done += 1
        for p in preds[c]:
            if depth[c] + 1 > depth[p]:
                depth[p] = depth[c] + 1
            out[p] -= 1
            if out[p] == 0:
                stack.append(p)
    if done != len(bad):
        raise CheckError("the bad configurations contain a directed cycle")
    return max(depth.values()) if depth else 0


def det_of(ms, tables, cyc):
    """Rule entries visited on the cycle: (site, left, self, right) -> next
    value of the site, for every site at every cycle configuration."""
    n = len(ms)
    det = {}
    for t, (c, _) in enumerate(cyc):
        nxt = cyc[(t + 1) % len(cyc)][0]
        for i in range(n):
            key = (i, c[i - 1], c[i], c[(i + 1) % n])
            if det.setdefault(key, nxt[i]) != nxt[i]:
                raise CheckError("the cycle reads entry %r in two ways" % (key,))
            if tables[i][key[1:]] != nxt[i]:
                raise CheckError("cycle entry %r is not a rule entry" % (key,))
    return det


def sink_kernel(ms, det, ng):
    """Sink kernel of the forced-NG digraph.  Returns (kernel, edge count)."""
    n = len(ms)
    succ = {}
    preds = {c: [] for c in ng}
    for c in ng:
        s = []
        for p in range(n):
            y = det.get((p, c[p - 1], c[p], c[(p + 1) % n]))
            if y is not None and y != c[p]:
                d = c[:p] + (y,) + c[p + 1:]
                if d in ng:
                    s.append(d)
        succ[c] = s
        for d in s:
            preds[d].append(c)
    out = {c: len(s) for c, s in succ.items()}
    kernel = set(ng)
    stack = [c for c in ng if out[c] == 0]
    while stack:
        c = stack.pop()
        kernel.discard(c)
        for p in preds[c]:
            out[p] -= 1
            if out[p] == 0:
                stack.append(p)
    return kernel, sum(len(s) for s in succ.values())


def row(label, value):
    print("  %-21s %s" % (label, value))


def analyse(name, v10):
    print("witnesses/%s" % name)
    d, ms, tables = load_witness(os.path.join(ROOT, "witnesses", name))
    entries = check_tables(ms, tables)
    n = len(ms)
    P = math.prod(ms)
    row("state vector", ms)
    row("product", "%d   (v1.0 value 4*3^(n-2) = %d)" % (P, 4 * 3 ** (n - 2)))
    if d.get("product") != P:
        raise CheckError("the file states product %r" % (d.get("product"),))
    row("rule tables", "total, outputs in range (%d entries)" % entries)

    row("v1.0 verifier", "docs/verify_witnesses.py reports:")
    sys.stdout.flush()
    if not v10.verify("n=%d" % n, ms, tuple(tables)):
        raise CheckError("docs/verify_witnesses.py rejects the system")

    rules = {(i,) + key: y for i, t in enumerate(tables) for key, y in t.items()}
    ok, msg, graph_len = S.verify(ms, rules)
    row("graph verifier", "sat_valid_system.verify reports: %s, cycle length %d"
        % (msg, graph_len))
    if not ok:
        raise CheckError("sat_valid_system.verify rejects the system")

    start = tuple(d["cycle_start"])
    if len(start) != n or any(not 0 <= start[i] < ms[i] for i in range(n)):
        raise CheckError("cycle_start %r is not a configuration" % (start,))
    cyc = walk_cycle(ms, tables, start)
    L = len(cyc)
    if L != graph_len or L != d.get("cycle_length"):
        raise CheckError("cycle lengths disagree: walk %d, graph verifier %d, "
                         "file %r" % (L, graph_len, d.get("cycle_length")))
    firings = [0] * n
    for _, mover in cyc:
        firings[mover] += 1
    good = {c for c, _ in cyc}
    bad = set(itertools.product(*[range(m) for m in ms])) - good
    longest = longest_bad_path(ms, tables, bad)
    row("good cycle length", L)
    row("firings per site", firings)
    row("bad configurations", len(bad))
    row("longest bad path", longest)

    det = det_of(ms, tables, cyc)
    moves = sum(1 for key, y in det.items() if y != key[2])
    kernel, edges = sink_kernel(ms, det, bad)
    row("detOf", "%d of the %d rule entries are read off the cycle "
        "(%d moves, %d stays)" % (len(det), entries, moves, len(det) - moves))
    row("forced-NG digraph", "%d vertices, %d edges" % (len(bad), edges))
    row("sink kernel", "empty" if not kernel else "%d vertices" % len(kernel))
    if kernel:
        raise CheckError("the sink kernel of the forced-NG digraph is not empty")

    got = {"state vector": ms, "product": P, "good cycle length": L,
           "firings per site": firings, "bad configurations": len(bad),
           "longest bad path": longest}
    wrong = [k for k, v in EXPECTED[name].items() if got[k] != v]
    for k in wrong:
        print("  MISMATCH %s: computed %r, the paper states %r"
              % (k, got[k], EXPECTED[name][k]))
    if wrong:
        raise CheckError("computed values differ from the values in the paper")
    row("values in the paper", "all match")


def main():
    v10 = load_v10_verifier()
    failed = []
    for name in WITNESSES:
        try:
            analyse(name, v10)
        except CheckError as e:
            failed.append(name)
            print("  FAIL: %s" % e)
        print()
    if failed:
        print("FAILED: %s" % ", ".join(failed))
        return 1
    print("Both systems are valid. M_9 <= 7776 and M_10 <= 23328.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
