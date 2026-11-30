#!/usr/bin/env python3
"""The family on (2,3,...,3) of the paper under subset moves.

The paper's section on the family (2,3,...,3) takes the rules of Dijkstra's
three-state solution and gives the bottom processor two states.  The rule
functions below are those of probes/verify_sol3v1_extended.py, copied without
change (that script runs its checks at import and cannot be imported).

Model (paper, "Two further models"): in a configuration with k > 0 privileged
processors, any nonempty subset of them moves in one step, so the
configuration has 2^k - 1 successors.  A system is valid in the subset-move
model when some set G of configurations satisfies
  (1) every configuration has a privileged processor,
  (2) every configuration of G has exactly one privileged processor,
  (3) the move from a configuration of G leads into G,
  (4) no sequence of subset steps leads from a configuration outside G back
      to itself,
  (5) every cycle of steps inside G contains a move of every processor.

Decision.  Such a G exists if and only if the graph of subset steps has no
sink and every strongly connected component that contains a cycle consists
of configurations with exactly one privileged processor and contains a move
of every processor.  If G exists, every configuration on a closed walk is in
G by (4), has one privileged processor by (2), and its component is then a
simple directed cycle, which is fair by (5).  Conversely the set of the
configurations on cycles is closed under the move, and it satisfies (1) to
(5).  This is the criterion of probes/audit_v1.2/encoding/models_1985.py.

The script builds the graph of subset steps explicitly.  Successors are
generated one at a time (Gray code over the subsets of the privileged
processors), and the strongly connected components are computed by an
iterative form of Tarjan's algorithm, so that the edges are never stored.
With the option "central" of the function, the same code runs on the steps
of single processors and decides properties (1) to (5) under the central
daemon; connectedness (6) holds when there is one cyclic component.

Controls: Dijkstra's three-state system (valid under subset moves), the
two-cycle system on (2,2,2,2) (valid), the paper's systems on (2,2,2,3) and
on (2,2,2,3,4) (not valid).  For the controls and for the family with
n <= 9 the verdict is compared with check_subset of models_1985.py, which
stores the whole graph.

The family runs for n = 3, 4, ... and stops at the first n whose graph is
not finished within the time limit (default 180 s for one n).

Usage:
  python3 probes/audit_v1.2/models/subset_moves_sol3v1.py [limit_seconds]
"""
import os
import sys
import time
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "encoding"))
import common as C  # noqa: E402
import models_1985 as M  # noqa: E402


def make_sol3v1_rules(state_counts):
    n = len(state_counts)

    def f_bottom(L, S, R):
        m = state_counts[0]
        if (S + 1) % m == R % m:
            return (S - 1) % m
        return S

    def f_top(L, S, R):
        m = state_counts[n - 1]
        if L % m == R % m and (L % m + 1) % m != S:
            return (L % m + 1) % m
        return S

    def make_f_middle(m):
        def f_middle(L, S, R):
            if (S + 1) % m == L % m:
                return L % m
            if (S + 1) % m == R % m:
                return R % m
            return S
        return f_middle

    fs = [f_bottom]
    for i in range(1, n - 1):
        fs.append(make_f_middle(state_counts[i]))
    fs.append(f_top)
    return fs


def rules_dict(ms, fs):
    """Rule functions as the dictionary {(i, left, own, right): new state}."""
    n = len(ms)
    return {(i, a, x, b): fs[i](a, x, b)
            for i in range(n)
            for a in range(ms[i - 1]) for x in range(ms[i]) for b in range(ms[(i + 1) % n])}


class TimeLimit(Exception):
    pass


def analyse(ms, rules, subset=True, limit=None):
    """Strongly connected components of the step graph, successors generated lazily."""
    n = len(ms)
    t0 = time.time()
    w = [1] * n
    for i in range(n - 2, -1, -1):
        w[i] = w[i + 1] * ms[i + 1]
    N = w[0] * ms[0]
    tab = [[[[rules[(i, a, x, b)] for b in range(ms[(i + 1) % n])]
             for x in range(ms[i])] for a in range(ms[i - 1])] for i in range(n)]

    def privileged(code):
        d = [0] * n
        r = code
        for i in range(n - 1, -1, -1):
            r, d[i] = divmod(r, ms[i])
        deltas = []
        mover = -1
        for i in range(n):
            x = d[i]
            y = tab[i][d[i - 1]][x][d[i + 1 - n]]
            if y != x:
                deltas.append((y - x) * w[i])
                mover = i
        return deltas, mover

    index = array("i", [-1]) * N
    low = array("i", [0]) * N
    onstack = bytearray(N)
    npriv = bytearray(N)
    mover_of = bytearray(N)
    counter = 0
    edges = 0
    comp_sizes = []
    several = 0
    unfair = 0
    max_priv = 0
    tstack = []
    for root in range(N):
        if index[root] != -1:
            continue
        deltas, mover = privileged(root)
        k = len(deltas)
        if k == 0:
            return {"sink": True, "valid": False, "configurations": N}
        npriv[root] = k
        mover_of[root] = mover if k == 1 else 255
        if k > max_priv:
            max_priv = k
        index[root] = low[root] = counter
        counter += 1
        tstack.append(root)
        onstack[root] = 1
        # frame: [vertex, deltas, step number t, current offset, number of successors]
        frames = [[root, deltas, 0, 0, (1 << k) - 1 if subset else k]]
        while frames:
            fr = frames[-1]
            v = fr[0]
            t = fr[2] + 1
            if t <= fr[4]:
                fr[2] = t
                dl = fr[1]
                if subset:
                    bit = (t & -t).bit_length() - 1
                    if (t ^ (t >> 1)) >> bit & 1:
                        fr[3] += dl[bit]
                    else:
                        fr[3] -= dl[bit]
                    u = v + fr[3]
                else:
                    u = v + dl[t - 1]
                edges += 1
                if limit is not None and not edges & 1048575 and time.time() - t0 > limit:
                    raise TimeLimit()
                if index[u] == -1:
                    deltas, mover = privileged(u)
                    k = len(deltas)
                    if k == 0:
                        return {"sink": True, "valid": False, "configurations": N}
                    npriv[u] = k
                    mover_of[u] = mover if k == 1 else 255
                    if k > max_priv:
                        max_priv = k
                    index[u] = low[u] = counter
                    counter += 1
                    tstack.append(u)
                    onstack[u] = 1
                    frames.append([u, deltas, 0, 0, (1 << k) - 1 if subset else k])
                elif onstack[u]:
                    if index[u] < low[v]:
                        low[v] = index[u]
            else:
                frames.pop()
                if frames:
                    p = frames[-1][0]
                    if low[v] < low[p]:
                        low[p] = low[v]
                if low[v] == index[v]:
                    comp = []
                    while True:
                        u = tstack.pop()
                        onstack[u] = 0
                        comp.append(u)
                        if u == v:
                            break
                    if len(comp) > 1:
                        comp_sizes.append(len(comp))
                        if any(npriv[u] != 1 for u in comp):
                            several += 1
                        elif len({mover_of[u] for u in comp}) != n:
                            unfair += 1
    return {"sink": False, "configurations": N, "edges": edges,
            "max_privileged": max_priv,
            "cyclic_components": len(comp_sizes), "sizes": sorted(comp_sizes),
            "with_several_privileged": several, "unfair": unfair,
            "valid": several == 0 and unfair == 0 and len(comp_sizes) > 0,
            "seconds": time.time() - t0}


def show(res):
    if res["sink"]:
        return "valid=False (a configuration without a privileged processor)"
    s = res["sizes"]
    sizes = str(s) if len(s) <= 4 else "%s... (%d)" % (s[:4], len(s))
    return ("valid=%s; cyclic components %d, sizes %s, with several privileged %d, unfair %d; "
            "%d configurations, %d steps, at most %d privileged") % (
        res["valid"], res["cyclic_components"], sizes, res["with_several_privileged"],
        res["unfair"], res["configurations"], res["edges"], res["max_privileged"])


def main():
    limit = float(sys.argv[1]) if len(sys.argv) > 1 else 180.0
    print("subset_moves_sol3v1.py   python %s   time limit for one n: %.0f s" % (
        sys.version.split()[0], limit))
    print()
    print("Controls (this script against check_subset of models_1985.py)")
    controls = []
    for n in range(3, 9):
        controls.append(("Dijkstra 3-state, n=%d" % n,) + M.dijkstra3(n) + (True,))
    controls.append(("two 8-cycles on (2,2,2,2)",) + M.gray_two_cycles() + (True,))
    for name in ("n4opt", "n5"):
        ms, rules = C.load_stored_witness(name)
        controls.append(("witness_%s" % name, ms, rules, False))
    ok = True
    for name, ms, rules, expected in controls:
        res = analyse(ms, rules, subset=True)
        ref = M.check_subset(ms, rules)["valid"]
        agree = res["valid"] == ref == expected
        ok = ok and agree
        print("%-26s m=%s product %d | subset moves: %s | models_1985: valid=%s | expected %s: %s" % (
            name, ",".join(map(str, ms)), C.product(ms), show(res), ref, expected,
            "agree" if agree else "DISAGREE"))
    print("controls as expected: %s" % ok)
    print()
    print("Family (2,3,...,3), rules of probes/verify_sol3v1_extended.py")
    valid_ns = []
    n = 3
    while True:
        ms = tuple([2] + [3] * (n - 1))
        rules = rules_dict(ms, make_sol3v1_rules(ms))
        cen = analyse(ms, rules, subset=False)
        central = cen["valid"] and cen["cyclic_components"] == 1
        try:
            res = analyse(ms, rules, subset=True, limit=limit)
        except TimeLimit:
            print("n=%d product %d: not finished within %.0f s; no verdict for this n; stop" % (
                n, C.product(ms), limit), flush=True)
            break
        line = "n=%d product %d | central daemon, (1) to (6): valid=%s, good cycle %s | subset moves: %s" % (
            n, C.product(ms), central, cen["sizes"][:3], show(res))
        if n <= 9:
            ref = M.check_subset(ms, rules)["valid"]
            ref_c = C.classify(ms, rules)["connected"]
            agree = (ref == res["valid"]) and (ref_c == central)
            ok = ok and agree
            line += " | models_1985: subset valid=%s, central valid=%s: %s" % (
                ref, ref_c, "agree" if agree else "DISAGREE")
        print(line + "   [%.0f s]" % res["seconds"], flush=True)
        if res["valid"]:
            valid_ns.append(n)
        n += 1
    print()
    print("valid under subset moves for n in %s" % valid_ns)
    print("all comparisons agree: %s" % ok)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
