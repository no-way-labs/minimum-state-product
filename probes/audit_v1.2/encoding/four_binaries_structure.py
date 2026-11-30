#!/usr/bin/env python3
"""Candidate good cycles on state vectors with four consecutive binary
sites: a check of the steps of a proof that such a vector carries no valid
system when n >= 5 (central daemon, six properties).

The proof is not in the paper.  Its steps, for a good cycle C of a valid
system whose sites 1, 2, 3, 4 are binary (site 0 = x on the left, site 5 mod n
= y on the right):
  T  every move of site 2 or site 3 on C lies in a run of six consecutive
     movers x,1,2,3,4,y ("LR traversal") or y,4,3,2,1,x ("RL traversal");
  D  all traversals of C have the same direction;
  R  if they are LR, site 1 moves only inside traversals (if RL, site 4);
  W  let c* be c with site 2 flipped (LR; site 3 for RL).  Following C from
     g* and replacing the four moves 1,2,3,4 of each traversal by the moves
     3,2,4,1 (RL: 2,3,1,4) gives a closed walk in which every move is a move
     entry of the dictionary of C, and which contains a configuration that is
     not on C.  A valid system contains the dictionary of its good cycle, so
     this closed walk is a second directed cycle: contradiction.
Each step uses only that the dictionary of C is single valued and that C is
a simple cycle on which every site moves.  The script therefore enumerates,
without a solver and without a bound on the length, every simple cycle
through 0^n that has a single-valued dictionary (each configuration of the
cycle with exactly one privileged site, its mover) and on which every site
moves, and it checks T, D, R and W on each.  A cycle on which W holds is the
good cycle of no valid system.

Usage:
  python3 probes/audit_v1.2/encoding/four_binaries_structure.py
"""
import sys
import time
from collections import Counter

sys.setrecursionlimit(10000)
LIMIT_S = 100


def candidate_cycles(ms, limit_s):
    n = len(ms)
    start = (0,) * n
    det = {}
    path = [start]
    movers = []
    onpath = {start}
    results = []
    t0 = time.time()
    state = {"nodes": 0, "truncated": False}

    def dfs(c):
        if state["truncated"]:
            return
        ctxs = [(i, c[i - 1], c[i], c[(i + 1) % n]) for i in range(n)]
        for i in range(n):
            for y in range(ms[i]):
                if y == c[i]:
                    continue
                trail = []
                ok = True
                for j in range(n):
                    val = y if j == i else c[j]
                    old = det.get(ctxs[j])
                    if old is None:
                        det[ctxs[j]] = val
                        trail.append(ctxs[j])
                    elif old != val:
                        ok = False
                        break
                if ok:
                    state["nodes"] += 1
                    if state["nodes"] % 20000 == 0 and time.time() - t0 > limit_s:
                        state["truncated"] = True
                    d = c[:i] + (y,) + c[i + 1:]
                    if d == start:
                        if len(set(movers) | {i}) == n:
                            results.append((list(path), movers + [i], dict(det)))
                    elif d not in onpath:
                        path.append(d)
                        onpath.add(d)
                        movers.append(i)
                        dfs(d)
                        path.pop()
                        onpath.discard(d)
                        movers.pop()
                for k in trail:
                    del det[k]
                if state["truncated"]:
                    return

    dfs(start)
    return results, state["nodes"], state["truncated"]


def check_cycle(ms, path, mv, det):
    """Returns (T, D, R, W, direction, number of traversals)."""
    n = len(ms)
    L = len(path)
    y = 5 % n

    def m(k):
        return mv[k % L]

    lr = [k for k in range(L) if m(k) == 2 and [m(k + j) for j in range(-2, 4)] == [0, 1, 2, 3, 4, y]]
    rl = [k for k in range(L) if m(k) == 2 and [m(k + j) for j in range(-3, 3)] == [y, 4, 3, 2, 1, 0]]
    twos = [k for k in range(L) if m(k) == 2]
    threes = [k for k in range(L) if m(k) == 3]
    covered3 = {(k + 1) % L for k in lr} | {(k - 1) % L for k in rl}
    T = set(twos) == set(lr) | set(rl) and not (set(lr) & set(rl)) and set(threes) == covered3
    D = T and (not lr or not rl) and bool(lr or rl)
    if not D:
        return T, D, False, False, None, len(lr) + len(rl)
    direction = "LR" if lr else "RL"
    if direction == "LR":
        starts = {(k - 1) % L for k in lr}          # index at which site 1 moves
        R = all(k in starts for k in range(L) if m(k) == 1)
        flip, order, inner = 2, (3, 2, 4, 1), (1, 2, 3)
    else:
        starts = {(k - 2) % L for k in rl}          # index at which site 4 moves
        R = all(k in starts for k in range(L) if m(k) == 4)
        flip, order, inner = 3, (2, 3, 1, 4), (4, 3, 2)
    if not R:
        return T, D, R, False, direction, len(starts)

    def star(c):
        return c[:flip] + (1 - c[flip],) + c[flip + 1:]

    def move_entry(c, i):
        """New value if the dictionary has a move entry for site i at c, else None."""
        val = det.get((i, c[i - 1], c[i], c[(i + 1) % n]))
        return val if val is not None and val != c[i] else None

    k0 = (min(starts) + 4) % L
    cur = star(path[k0])
    first = cur
    cycle_set = set(path)
    off = 0
    k = k0
    steps = 0
    ok = True
    while steps < L and ok:
        if k % L in starts:
            for i in order:
                val = move_entry(cur, i)
                if val is None:
                    ok = False
                    break
                off += cur not in cycle_set
                cur = cur[:i] + (val,) + cur[i + 1:]
            k += 4
            steps += 4
            ok = ok and cur == star(path[k % L])
        else:
            z = m(k)
            val = move_entry(cur, z)
            if z in inner or val is None or val != path[(k + 1) % L][z]:
                ok = False
                break
            off += cur not in cycle_set
            cur = cur[:z] + (val,) + cur[z + 1:]
            k += 1
            steps += 1
            ok = ok and cur == star(path[k % L])
    W = ok and steps == L and cur == first and off > 0
    return T, D, R, W, direction, len(starts)


def main():
    print("four_binaries_structure.py   python %s" % sys.version.split()[0])
    vectors = [(2, 2, 2, 2, 2), (3, 2, 2, 2, 2), (4, 2, 2, 2, 2), (5, 2, 2, 2, 2),
               (2, 2, 2, 2, 2, 2), (3, 2, 2, 2, 2, 2), (3, 2, 2, 2, 2, 3), (4, 2, 2, 2, 2, 2)]
    for ms in vectors:
        assert all(ms[i] == 2 for i in (1, 2, 3, 4))
        t0 = time.time()
        cyc, nodes, truncated = candidate_cycles(ms, LIMIT_S)
        tally = Counter()
        lens = Counter()
        ntrav = Counter()
        for path, mv, det in cyc:
            T, D, R, W, direction, nt = check_cycle(ms, path, mv, det)
            tally[(T, D, R, W)] += 1
            lens[len(path)] += 1
            ntrav[(direction, nt)] += 1
        print("%-13s search nodes %d, %s; candidate cycles through 0^n: %d; lengths %s; "
              "(direction, traversals) %s; (T, D, R, W) %s   [%.0f s]"
              % (",".join(map(str, ms)), nodes,
                 "enumeration complete" if not truncated else "STOPPED at the time limit (sample only)",
                 len(cyc), dict(sorted(lens.items())), dict(ntrav), dict(tally), time.time() - t0),
              flush=True)


if __name__ == "__main__":
    main()
