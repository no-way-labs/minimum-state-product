#!/usr/bin/env python3
"""End-to-end test of the closed walk W.

For a state vector m, enumerate by exhaustive depth-first search every
directed cycle through 0^n such that
  * the rule entries read off the cycle (the mover takes its new state at the
    context it sees, every other processor keeps its state at the context it
    sees) form a single-valued dictionary, and
  * every processor moves on the cycle.
No bound on the length.  For each cycle and each block of four cyclically
consecutive binary processors, verify the steps of the proof and build W.

usage: end_to_end.py m_0,m_1,...,m_{n-1} [time limit in seconds] [control]

With the third argument "control" the block is forced to start at index 1
although P_4 is not binary (negative control: the checks must fail on some
cycles, and the reasons are tallied instead of printed per cycle).
"""
import sys, time
from collections import Counter

m = tuple(int(t) for t in sys.argv[1].split(','))
LIMIT = float(sys.argv[2]) if len(sys.argv) > 2 else 540.0
n = len(m)
sys.setrecursionlimit(100000)
T0 = time.time()

def ctx(c, i):
    return (c[i - 1], c[i], c[(i + 1) % n])

base = (0,) * n
stats = Counter()
lengths, ntrav, dirs = Counter(), Counter(), Counter()
CONTROL = len(sys.argv) > 3 and sys.argv[3] == 'control'
blocks = [b for b in range(n) if all(m[(b + k) % n] == 2 for k in range(4))]
if CONTROL:
    assert not blocks and m[1] == m[2] == m[3] == 2
    blocks = [1]
reasons = Counter()
assert blocks, "no four cyclically consecutive binary processors"
complete = True

# ---------------------------------------------------------------- the checks
def reflect(confs, movers, D, b):
    """Reflection i -> (2b+3) - i, which maps the block b..b+3 to itself in
    the opposite order (lem. on symmetries, cases (b) and (c))."""
    s = 2 * b + 3
    pi = lambda i: (s - i) % n
    rc = [tuple(c[pi(i)] for i in range(n)) for c in confs]
    rm = [pi(i) for i in movers]
    rD = {(pi(i), (k[2], k[1], k[0])): v for (i, k), v in D.items()}
    return rc, rm, rD

def verify(confs, movers, D, b):
    """confs[t] --movers[t]--> confs[t+1], cyclic; D the dictionary."""
    L = len(confs)
    P = [(b + k) % n for k in range(6)]      # x, P_1..P_4, y in proof indices
    x, p1, p2, p3, p4, y = (b - 1) % n, b, (b + 1) % n, (b + 2) % n, (b + 3) % n, (b + 4) % n
    mu = lambda t: movers[t % L]
    # Step 2/3: every move of P_2 or P_3 lies in a traversal window
    starts = {}
    for t in range(L):
        if mu(t) in (p2, p3):
            off = 1 if mu(t) == p2 else 2
            if [mu(t - off + k) for k in range(-1, 5)] == [x, p1, p2, p3, p4, y]:
                starts[(t - off) % L] = 'LR'
            else:
                off = 2 if mu(t) == p2 else 1
                if [mu(t - off + k) for k in range(-1, 5)] == [y, p4, p3, p2, p1, x]:
                    starts[(t - off) % L] = 'RL'
                else:
                    return "a move of P_2 or P_3 outside a traversal"
    if not starts:
        return "no traversal"
    inwin = {}
    for s in starts:
        for k in range(4):
            if (s + k) % L in inwin:
                return "traversals overlap"
            inwin[(s + k) % L] = s
    # Step 4: phases alternate
    order = sorted(starts)
    ph = [(confs[s][p2], confs[s][p3]) for s in order]
    for i in range(len(ph)):
        a_, b_ = ph[i], ph[(i + 1) % len(ph)]
        if (a_[0] ^ b_[0], a_[1] ^ b_[1]) != (1, 1):
            return "phases do not alternate"
    # Step 6: one direction
    if len(set(starts.values())) != 1:
        return "both directions occur"
    d = starts[order[0]]
    if d == 'RL':
        rc, rm, rD = reflect(confs, movers, D, b)
        r = verify(rc, rm, rD, b)
        return r if r != 'ok' else 'ok-reflected'
    # Step 7: value of P_1 tied to the phase, P_1 moves only in traversals
    a_by_phase = {}
    for s in order:
        a_by_phase.setdefault((confs[s][p2], confs[s][p3]), set()).add(confs[s][p1])
    vals = list(a_by_phase.values())
    if len(vals) != 2 or any(len(v) != 1 for v in vals) or vals[0] == vals[1]:
        return "P_1 not tied to the phase"
    for t in range(L):
        if movers[t] == p1 and t not in inwin:
            return "P_1 moves outside a traversal"
    # Step 8: the walk W
    star = lambda c: tuple((1 - c[i]) if i == p2 else c[i] for i in range(n))
    def move(c, i):
        k = (i, ctx(c, i))
        if k not in D or D[k] == c[i]:
            return None
        return tuple(D[k] if j == i else c[j] for j in range(n))
    t = order[0]
    cur = star(confs[t])
    W = [cur]
    twoPriv = 0
    steps = 0
    while steps < L:
        if t % L in starts:
            for idx, i in enumerate((p3, p2, p4, p1)):
                cur = move(cur, i)
                if cur is None:
                    return f"lifted move {idx + 1} is not an entry of the dictionary"
                W.append(cur)
                if idx == 1:               # the configuration U
                    c0 = confs[t % L]
                    if cur != tuple((1 - c0[j]) if j == p3 else c0[j] for j in range(n)):
                        return "U is not g_1 with P_3 flipped"
                    priv = [j for j in range(n)
                            if (j, ctx(cur, j)) in D and D[(j, ctx(cur, j))] != cur[j]]
                    if not (p1 in priv and p4 in priv):
                        return "U does not have P_1 and P_4 privileged"
                    if cur in confset:
                        return "U lies on the cycle"
                    twoPriv += 1
            t += 4; steps += 4
        else:
            z = mu(t)
            if z in (p1, p2, p3):
                return "outside mover sees P_2"
            cur = move(cur, z)
            if cur is None:
                return "outside move is not an entry at the starred configuration"
            W.append(cur)
            t += 1; steps += 1
        if cur != star(confs[t % L]):
            return "walk does not track the starred cycle"
    if steps != L or W[-1] != W[0] or twoPriv == 0:
        return "walk not closed"
    return 'ok'

def on_cycle(confs, movers, D):
    global confset
    stats['cycles'] += 1
    lengths[len(confs)] += 1
    confset = set(confs)
    for b in blocks:
        r = verify(confs, movers, D, b)
        stats['block checks'] += 1
        if r.startswith('ok'):
            stats['block checks passed'] += 1
            dirs['RL' if r.endswith('reflected') else 'LR'] += 1
        else:
            stats['FAILED'] += 1
            reasons[r] += 1
            if not CONTROL:
                print("FAIL", r, "block", b, "cycle", confs, "movers", movers)
    # number of traversals for the first block
    b = blocks[0]
    L = len(confs)
    ntrav[sum(1 for t in range(L) if movers[t] == (b + 1) % n)] += 1

# ------------------------------------------------------------------ the DFS
D = {}
path = [base]
onpath = {base}
movers = []
moved = [0] * n

def dfs(c):
    global complete
    stats['nodes'] += 1
    if stats['nodes'] % 4096 == 0 and time.time() - T0 > LIMIT:
        complete = False
        return
    cx = [ctx(c, i) for i in range(n)]
    # processors whose entry here is already fixed
    forced = None
    for i in range(n):
        v = D.get((i, cx[i]))
        if v is not None and v != c[i]:
            if forced is not None:
                return                      # two privileged processors
            forced = (i, v)
    for i in range(n):
        if forced is not None and i != forced[0]:
            continue
        if forced is None and (i, cx[i]) in D:
            continue                        # fixed to keep its state
        for w in range(m[i]):
            if w == c[i] or (forced is not None and w != forced[1]):
                continue
            added = []
            for j in range(n):
                k = (j, cx[j])
                if k not in D:
                    D[k] = w if j == i else c[j]
                    added.append(k)
            c2 = c[:i] + (w,) + c[i + 1:]
            movers.append(i); moved[i] += 1
            if c2 == base:
                if all(moved):
                    on_cycle(list(path), list(movers), D)
            elif c2 not in onpath:
                path.append(c2); onpath.add(c2)
                dfs(c2)
                path.pop(); onpath.discard(c2)
            movers.pop(); moved[i] -= 1
            for k in added:
                del D[k]
            if not complete:
                return

dfs(base)
print(f"state vector {m}; blocks of four binaries start at {blocks}")
print(f"enumeration complete: {complete}; search nodes: {stats['nodes']}; "
      f"time {time.time() - T0:.1f} s")
print(f"cycles: {stats['cycles']}; lengths: {dict(sorted(lengths.items()))}")
print(f"moves of P_2 of the first block per cycle (number of traversals): "
      f"{dict(sorted(ntrav.items()))}")
print(f"(cycle, block) pairs checked: {stats['block checks']}; passed: "
      f"{stats['block checks passed']}; failed: {stats['FAILED']}; "
      f"direction LR/RL: {dict(dirs)}")
if CONTROL:
    print("negative control, reasons of failure:", dict(reasons))
    sys.exit(0)
sys.exit(1 if stats['FAILED'] else 0)
