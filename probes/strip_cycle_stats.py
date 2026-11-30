#!/usr/bin/env python3
"""Measure cycle statistics of the CLB and CUP-2 ternary-strip rule tables.

Usage: strip_cycle_stats.py NMIN NMAX [--xcheck] [--corpus] [--json]
"""
import importlib.util
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
R = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(R, "probes"))
sys.path.insert(0, os.path.join(R, "probes", "satlab"))
import sat_valid_system as S      # noqa: E402  verify(ms, rules)
import seeded_insert as SI        # noqa: E402  cycle(ms, rules)
import cup2_theorem as C2         # noqa: E402  build_system(n), tables
from verifier import verify_system  # noqa: E402


# ---------------------------------------------------------------- CLB(n)
def build_clb(n):
    """Literal generalisation of probes/clb_witness_8748.py::build_system
    (n = 9 there), with the per-entry counts computed by enumerating only
    the configurations that match the entry."""
    ms = tuple([2] + [3] * (n - 2) + [2])
    up_down = list(range(n)) + list(range(n - 2, 0, -1))
    cycle = [tuple([0] * n)]
    visited = {cycle[0]}
    full = up_down * 3
    movers = None
    for step, mover in enumerate(full):
        config = list(cycle[-1])
        config[mover] = (config[mover] + 1) % ms[mover]
        nc = tuple(config)
        if nc == cycle[0]:
            movers = full[:step + 1]
            break
        if nc in visited:
            raise RuntimeError("cycle did not close")
        visited.add(nc)
        cycle.append(nc)
    if movers is None:
        raise RuntimeError("cycle did not close in 3 laps")
    good_set = set(cycle)

    det = {}
    for idx, c in enumerate(cycle):
        c_next = cycle[(idx + 1) % len(cycle)]
        mv = movers[idx]
        for p in range(n):
            key = (p, c[(p - 1) % n], c[p], c[(p + 1) % n])
            val = c_next[p] if p == mv else c[p]
            if key in det and det[key] != val:
                raise RuntimeError("inconsistent determined entry %s" % (key,))
            det[key] = val

    free_entries = []
    for p in range(n):
        for a in range(ms[(p - 1) % n]):
            for x in range(ms[p]):
                for b in range(ms[(p + 1) % n]):
                    if (p, a, x, b) not in det:
                        free_entries.append((p, a, x, b))

    edge_costs, good_counts = {}, {}
    for key in free_entries:
        p, a, x, b = key
        fixed = ((p - 1) % n, p, (p + 1) % n)
        others = [j for j in range(n) if j not in fixed]
        ng = [0] * ms[p]
        gc = [0] * ms[p]
        base = [0] * n
        base[(p - 1) % n], base[p], base[(p + 1) % n] = a, x, b
        for vals in itertools.product(*[range(ms[j]) for j in others]):
            for j, v in zip(others, vals):
                base[j] = v
            if tuple(base) in good_set:
                continue
            for out in range(ms[p]):
                if out == x:
                    continue
                base[p] = out
                if tuple(base) in good_set:
                    gc[out] += 1
                else:
                    ng[out] += 1
            base[p] = x
        for out in range(ms[p]):
            edge_costs[(key, out)] = 0 if out == x else ng[out]
            good_counts[(key, out)] = 0 if out == x else gc[out]

    comp = dict(det)
    for key in free_entries:
        p, a, x, b = key
        best_out, best_good, best_ng = x, 0, float("inf")
        for out in range(ms[p]):
            ngv = edge_costs[(key, out)]
            g = good_counts[(key, out)]
            if g > best_good or (g == best_good and ngv < best_ng):
                best_out, best_good, best_ng = out, g, ngv
        comp[key] = best_out

    fixes = []
    for c in itertools.product(*[range(m) for m in ms]):
        if any(comp[(p, c[(p - 1) % n], c[p], c[(p + 1) % n])] != c[p]
               for p in range(n)):
            continue
        best_key, best_cost, best_out_val = None, float("inf"), None
        for p in range(n):
            key = (p, c[(p - 1) % n], c[p], c[(p + 1) % n])
            if key not in det:
                for out in range(ms[p]):
                    if out != c[p]:
                        cost = edge_costs.get((key, out), 0)
                        if cost < best_cost:
                            best_cost, best_key, best_out_val = cost, key, out
        if best_key:
            comp[best_key] = best_out_val
            fixes.append((c, best_key, best_out_val))
    return ms, comp, cycle, movers, det, free_entries, fixes


# -------------------------------------------------------------- CUP-2(n)
def build_cup2(n):
    ms, fs = C2.build_system(n)
    ms = tuple(ms)
    rules = {}
    for i in range(n):
        for a in range(ms[i - 1]):
            for x in range(ms[i]):
                for b in range(ms[(i + 1) % n]):
                    rules[(i, a, x, b)] = fs[i](a, x, b)
    return ms, rules


def lean_cycle(n):
    """cup2CycleVal / cup2CycleMoverVal of lean/LeanMn/Cycle.lean."""
    def val(t, j):
        if t < n:
            return 1 if j < t else 0
        if t < 2 * n - 2:
            return 1 if j < 2 * n - 1 - t else (2 if j < n - 1 else 1)
        k = t - (2 * n - 2)
        if k == 0:
            return 1 if j == 0 else (2 if j < n - 1 else 1)
        return 0 if j < k else (2 if j < n - 1 else 1)

    def mover(t):
        if t < n:
            return t
        if t < 2 * n - 2:
            return 2 * n - 2 - t
        return t - (2 * n - 2)
    T = 3 * n - 2
    return ([tuple(val(t, j) for j in range(n)) for t in range(T)],
            [mover(t) for t in range(T)])


# ------------------------------------------------------------ measuring
def cyc_period(seq):
    L = len(seq)
    for p in range(1, L + 1):
        if L % p == 0 and all(seq[i] == seq[(i + p) % L] for i in range(L)):
            return p


def worst_steps(succ, target):
    """Max number of moves an execution can make from a configuration
    outside `target` before it first enters `target`; also whether the
    digraph of moves between configurations outside `target` is acyclic."""
    P = len(succ)
    rem = [0] * P
    preds = [[] for _ in range(P)]
    for c in range(P):
        if target[c]:
            continue
        k = 0
        for _, d in succ[c]:
            if not target[d]:
                k += 1
                preds[d].append(c)
        rem[c] = k
    steps = [0] * P
    stack = [c for c in range(P) if not target[c] and rem[c] == 0]
    for c in stack:
        steps[c] = 1
    done = 0
    while stack:
        c = stack.pop()
        done += 1
        sc = steps[c] + 1
        for p in preds[c]:
            if steps[p] < sc:
                steps[p] = sc
            rem[p] -= 1
            if rem[p] == 0:
                stack.append(p)
    nbad = P - sum(target)
    w = max(steps) if nbad else 0
    arg = [c for c in range(P) if steps[c] == w][:4] if nbad else []
    return done == nbad, w, arg


def measure(ms, rules, xcheck):
    n = len(ms)
    t0 = time.time()
    configs = list(itertools.product(*[range(m) for m in ms]))
    P = len(configs)
    mult = [1] * n
    for i in range(n - 2, -1, -1):
        mult[i] = mult[i + 1] * ms[i + 1]
    succ = []
    for ci, c in enumerate(configs):
        s = []
        for i in range(n):
            y = rules[(i, c[i - 1], c[i], c[(i + 1) % n])]
            if y != c[i]:
                s.append((i, ci + (y - c[i]) * mult[i]))
        succ.append(s)
    res = {"n": n, "P": P, "dead": sum(1 for s in succ if not s)}

    ok, msg, Lcore = S.verify(ms, rules)          # repo verifier, good = cycle
    res["satlab_verify"] = (ok, msg, Lcore)
    cyc = SI.cycle(ms, rules)                      # [(config, mover, new)]
    movers = [m for (_, m, _) in cyc]
    L = len(cyc)
    res["L"] = L
    res["T_mu"] = cyc_period(movers)
    res["fire_counts"] = [movers.count(i) for i in range(n)]
    # rotate the cycle to start at the all-zero configuration if present
    cfgs = [c for (c, _, _) in cyc]
    z = tuple([0] * n)
    if z in cfgs:
        k = cfgs.index(z)
        cfgs = cfgs[k:] + cfgs[:k]
        movers = movers[k:] + movers[:k]
    res["cycle"] = cfgs
    res["movers"] = movers

    def idx(c):
        return sum(c[i] * mult[i] for i in range(n))
    oncyc = bytearray(P)
    for c in cfgs:
        oncyc[idx(c)] = 1
    res["single_priv_on_cycle"] = all(len(succ[idx(c)]) == 1 for c in cfgs)

    acyc, w, arg = worst_steps(succ, oncyc)
    res["bad_offcycle"] = P - L
    res["acyclic_offcycle"] = acyc
    res["worst_steps_to_cycle"] = w
    res["longest_bad_path_moves"] = w - 1
    res["hardest"] = ["".join(map(str, configs[c])) for c in arg]

    # maximal closed set of configurations with exactly one privileged site
    inset = bytearray(1 if len(s) == 1 else 0 for s in succ)
    res["single_priv_total"] = sum(inset)
    preds1 = [[] for _ in range(P)]
    for c in range(P):
        if inset[c]:
            preds1[succ[c][0][1]].append(c)
    stack = [c for c in range(P) if inset[c] and not inset[succ[c][0][1]]]
    while stack:
        c = stack.pop()
        if not inset[c]:
            continue
        inset[c] = 0
        for p in preds1[c]:
            if inset[p]:
                stack.append(p)
    res["closed_single_priv"] = sum(inset)
    basin = bytearray(oncyc)
    stack = [c for c in range(P) if oncyc[c]]
    while stack:
        c = stack.pop()
        for p in preds1[c]:
            if inset[p] and not basin[p]:
                basin[p] = 1
                stack.append(p)
    res["basin"] = sum(basin)
    res["tails"] = sum(basin) - L
    acyc2, w2, _ = worst_steps(succ, basin)
    res["acyclic_offbasin"] = acyc2
    res["worst_steps_to_basin"] = w2

    if xcheck:
        def mk(i):
            return lambda a, x, b: rules[(i, a, x, b)]
        v = verify_system(list(ms), [mk(i) for i in range(n)])
        res["verifier_py"] = (bool(v["valid"]), v.get("cycle_length"),
                              len(v.get("good_configs", ())))
    res["secs"] = round(time.time() - t0, 1)
    return res


def show(tag, r, extra=""):
    print("%-5s n=%2d P=%6d dead=%d satlab=%s L=%d T_mu=%d fire=%s "
          "bad=%d acyc=%s worst_to_cycle=%d longest_bad_path=%d hardest=%s | "
          "single_priv=%d closed=%d basin=%d tails=%d worst_to_basin=%d %s%s "
          "[%.1fs]" % (
              tag, r["n"], r["P"], r["dead"], r["satlab_verify"], r["L"],
              r["T_mu"], r["fire_counts"], r["bad_offcycle"],
              r["acyclic_offcycle"], r["worst_steps_to_cycle"],
              r["longest_bad_path_moves"], r["hardest"][:2],
              r["single_priv_total"], r["closed_single_priv"], r["basin"],
              r["tails"], r["worst_steps_to_basin"],
              ("verifier.py=%s " % (r["verifier_py"],)) if "verifier_py" in r
              else "", extra, r["secs"]), flush=True)


def main():
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    xcheck = "--xcheck" in sys.argv
    rows = []

    if "--corpus" in sys.argv:
        d = json.load(open(os.path.join(R, "corpus_canonical.json")))
        print("corpus top-level:", type(d).__name__,
              list(d.keys())[:12] if isinstance(d, dict) else len(d))

        def walk(o):
            if isinstance(o, dict):
                if any(isinstance(v, list) and v == [2, 3, 3, 3, 3, 3, 3, 3, 2]
                       for v in o.values()):
                    yield o
                for v in o.values():
                    yield from walk(v)
            elif isinstance(o, list):
                for v in o:
                    yield from walk(v)
        for rec in walk(d):
            print("corpus strip record:", {
                k: (v if len(str(v)) < 120 else str(v)[:120] + "...")
                for k, v in rec.items()})

    # CUP-2 entry tags
    tabs = {"bot": C2.T_bot, "low": C2.T_low, "mid": C2.T_mid,
            "high": C2.T_high, "top": C2.T_top}
    ent = [(nm, k, v) for nm, t in tabs.items() for k, v in t.items()]
    priv = [e for e in ent if e[2] != e[1][1]]
    cpy_priv = [e for e in priv if e[2] in (e[1][0], e[1][2])]
    anom = [e for e in priv if e[2] not in (e[1][0], e[1][2])]
    cpy_all = [e for e in ent if e[2] in (e[1][0], e[1][2])]
    print("CUP-2 tables: entries=%d privileged=%d copy-neighbor(privileged)=%d "
          "anomalous(privileged, out not in {L,R})=%d copy-neighbor(all 87)=%d"
          % (len(ent), len(priv), len(cpy_priv), len(anom), len(cpy_all)))
    print("  anomalous entries:", anom)
    print("  per-table privileged:", {nm: sum(1 for e in priv if e[0] == nm)
                                      for nm in tabs})

    if xcheck and nmin <= 9 <= nmax:
        import clb_witness_8748 as W
        t0 = time.time()
        _, _, comp9 = W.build_system()
        mine = build_clb(9)[1]
        print("clb_witness_8748.build_system() table == build_clb(9): %s "
              "(%d entries) [%.1fs]" % (comp9 == mine, len(comp9),
                                         time.time() - t0), flush=True)

    for n in range(nmin, nmax + 1):
        lc, lm = lean_cycle(n)
        row = {"n": n}
        if n >= 4:
            try:
                ms, comp, cycle, movers, det, free, fixes = build_clb(n)
                r = measure(ms, comp, xcheck)
                r["fixes"] = len(fixes)
                r["det"] = len(det)
                r["free"] = len(free)
                r["cycle_is_lean_form"] = (r["cycle"] == lc and r["movers"] == lm)
                show("CLB", r, "fixes=%d det=%d free=%d cycle==closed_form:%s "
                     "fix_sites=%s" % (len(fixes), len(det), len(free),
                                       r["cycle_is_lean_form"],
                                       [k[0] for _, k, _ in fixes]))
                row["clb"] = r
                clb_rules = comp
            except Exception as e:  # construction failed at this n
                print("CLB   n=%d construction failed: %r" % (n, e), flush=True)
                clb_rules = None
        ms2, rules2 = build_cup2(n)
        r2 = measure(ms2, rules2, xcheck)
        r2["cycle_is_lean_form"] = (r2["cycle"] == lc and r2["movers"] == lm)
        diff = (sum(1 for k in rules2 if clb_rules[k] != rules2[k])
                if clb_rules else None)
        show("CUP2", r2, "cycle==closed_form:%s entries_differing_from_CLB=%s/%d"
             % (r2["cycle_is_lean_form"], diff, len(rules2)))
        row["cup2"] = r2
        rows.append(row)

    print("\n n | CLB: L T_mu basin n^2-2n+8 tails n^2-5n+10 worst(cycle) "
          "worst(basin) floor((3n^2-4n-11)/4) fixes n-3 | CUP2: L T_mu basin "
          "(n+2)(n+3)/2-5 tails n(n-1)/2 worst(cycle) worst(basin) | 3n-2 | "
          "basin diff, -(n-4)(n-5)/2")
    for row in rows:
        n = row["n"]
        a = row.get("clb")
        b = row["cup2"]
        ca = ("%d %d %d %d %d %d %d %d %d %d %d" % (
            a["L"], a["T_mu"], a["basin"], n * n - 2 * n + 8, a["tails"],
            n * n - 5 * n + 10, a["worst_steps_to_cycle"],
            a["worst_steps_to_basin"], (3 * n * n - 4 * n - 11) // 4,
            a["fixes"], n - 3)) if a else "-"
        cb = "%d %d %d %d %d %d %d %d" % (
            b["L"], b["T_mu"], b["basin"], (n + 2) * (n + 3) // 2 - 5,
            b["tails"], n * (n - 1) // 2, b["worst_steps_to_cycle"],
            b["worst_steps_to_basin"])
        dd = ("%d, %d" % (b["basin"] - a["basin"], -(n - 4) * (n - 5) // 2)
              if a else "-")
        print("%2d | %s | %s | %d | %s" % (n, ca, cb, 3 * n - 2, dd))

    for row in rows:
        for fam in ("clb", "cup2"):
            if fam in row:
                row[fam] = {k: v for k, v in row[fam].items()
                            if k not in ("cycle",)}
    if "--json" in sys.argv:
        with open(os.path.join(OUT, "strip_stats_%d_%d.json" % (nmin, nmax)),
                  "w") as f:
            json.dump(rows, f)


if __name__ == "__main__":
    main()
