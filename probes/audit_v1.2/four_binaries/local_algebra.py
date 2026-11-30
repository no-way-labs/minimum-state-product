#!/usr/bin/env python3
"""Checks of the local algebra in the proof that four cyclically consecutive
binary processors exclude properties (1)-(5).  Block = P_1..P_4, x = P_0,
y = P_5 (y = x when n = 5).  Contexts are (left, own, right).  Exact, no solver.
"""
import itertools, sys

def ctx(c, i):
    n = len(c)
    return (c[(i - 1) % n], c[i], c[(i + 1) % n])

def run(c, movers):
    """Flip the binary processors in `movers` in order; return the list of
    configurations and the dictionary of entries (i, context) -> 'S'/'F'."""
    n = len(c)
    confs, D = [tuple(c)], {}
    c = list(c)
    for step in range(len(movers) + 1):
        mv = movers[step] if step < len(movers) else None
        for i in range(n):
            k = (i, ctx(c, i))
            e = 'F' if i == mv else 'S'
            if step == len(movers) and i not in (1, 2, 3, 4):
                continue          # the mover after the traversal is x or y
            assert D.get(k, e) == e, "traversal inconsistent with itself"
            D[k] = e
        if mv is not None:
            c[mv] ^= 1
            confs.append(tuple(c))
    return confs, D

def F3(direction, a, u, v, d):
    """Closed-form entries of P_2 and P_3 claimed in Step 5 of the proof."""
    A, U, V, Dd = 1 - a, 1 - u, 1 - v, 1 - d
    if direction == 'LR':
        t2 = {(a, u, v): 'S', (A, u, v): 'F', (A, U, v): 'S', (A, U, V): 'S'}
        t3 = {(u, v, d): 'S', (U, v, d): 'F', (U, V, d): 'S', (U, V, Dd): 'S'}
    else:
        t3 = {(u, v, d): 'S', (u, v, Dd): 'F', (u, V, Dd): 'S', (U, V, Dd): 'S'}
        t2 = {(a, u, v): 'S', (a, u, V): 'F', (a, U, V): 'S', (A, U, V): 'S'}
    return t2, t3

def outer_frames():
    """(n, list of (xi, eta, base configuration with block zeroed))."""
    for n in (5, 6, 7, 8):
        for mx in (2, 3, 4):
            for my in ((None,) if n == 5 else (2, 3, 4)):
                for xi in range(mx):
                    for eta in ((xi,) if n == 5 else range(my)):
                        for rest in itertools.product(range(2), repeat=max(0, n - 6)):
                            c = [0] * n
                            c[0] = xi
                            if n > 5:
                                c[5] = eta
                                for k, r in enumerate(rest):
                                    c[6 + k] = r
                            yield n, xi, eta, c

BITS = list(itertools.product((0, 1), repeat=4))
ok = True
def check(cond, msg):
    global ok
    if not cond:
        ok = False
        print("FAIL:", msg)

# ---- Part 1: entries forced by an LR and an RL traversal -------------------
cnt = 0
for n, xi, eta, base in outer_frames():
    for (a, u, v, d) in BITS:
        c = list(base); c[1:5] = [a, u, v, d]
        for direction, movers in (('LR', [1, 2, 3, 4]), ('RL', [4, 3, 2, 1])):
            confs, D = run(c, movers)
            t2 = {k[1]: e for k, e in D.items() if k[0] == 2}
            t3 = {k[1]: e for k, e in D.items() if k[0] == 3}
            f2, f3 = F3(direction, a, u, v, d)
            check(t2 == f2 and t3 == f3, f"F3 {direction} {n} {(a,u,v,d)}")
            # the other block entries used in the lift
            if direction == 'LR':
                check(D[(1, (xi, a, u))] == 'F', "P_1 entry at g_1")
                check(D[(4, (1 - v, d, c[5 % n]))] == 'F', "P_4 entry at g_4")
            cnt += 1
print(f"Part 1: {cnt} traversals simulated (n = 5..8, both directions, all "
      f"block values, outer values); P_2 and P_3 entries equal the stated tables: {ok}")

# ---- Part 2: mixed directions; Part 2b: value of P_1 per phase -------------
def consistent(desc):
    T2, T3 = {}, {}
    for (direction, a, u, v, d) in desc:
        t2, t3 = F3(direction, a, u, v, d)
        for T, t in ((T2, t2), (T3, t3)):
            for k, e in t.items():
                if T.get(k, e) != e:
                    return None
                T[k] = e
    return T2, T3

n_mixed = n_mixed_cons = n_single = n_single_cons = 0
for (p, q) in ((0, 0), (0, 1), (1, 0), (1, 1)):
    P, Q = 1 - p, 1 - q
    descs = [(dr, a, u, v, d) for dr in ('LR', 'RL') for (u, v) in ((p, q), (P, Q))
             for a in (0, 1) for d in (0, 1)]
    for mask in range(1, 1 << len(descs)):
        S = [descs[i] for i in range(len(descs)) if mask >> i & 1]
        phases = {(s[2], s[3]) for s in S}
        dirs = {s[0] for s in S}
        if len(phases) < 2:
            continue                      # both phases occur on the cycle
        T = consistent(S)
        if len(dirs) == 2:
            n_mixed += 1
            if T is not None:
                n_mixed_cons += 1
                check(False, f"mixed directions consistent: {S}")
        else:
            n_single += 1
            if T is None:
                continue
            n_single_cons += 1
            dr = S[0][0]
            # LR: the value of P_1 before a traversal is a function of the
            # phase, opposite in the two phases.  RL: the same for P_4.
            idx = 1 if dr == 'LR' else 4
            v0 = {s[idx] for s in S if (s[2], s[3]) == (p, q)}
            v1 = {s[idx] for s in S if (s[2], s[3]) == (P, Q)}
            check(len(v0) == 1 and len(v1) == 1 and v0 != v1,
                  f"outer block value not tied to phase: {S}")
            if dr == 'LR':
                a0 = next(iter(v0)); A0 = 1 - a0
                T2 = T[0]
                check(T2[(A0, p, q)] == 'F' and T2[(a0, P, Q)] == 'F'
                      and T2[(a0, p, q)] == 'S' and T2[(A0, P, Q)] == 'S',
                      "P_2 table of Step 7")
                # Part 3: P_1 outside traversals.  In phase (u,v), P_2 is not
                # privileged, so P_1 has the value with a stay entry; after a
                # move of P_1 the context of P_2 is a flip entry.
                for (u, v) in ((p, q), (P, Q)):
                    nonflip = [c1 for c1 in (0, 1) if T2.get((c1, u, v)) != 'F']
                    check(len(nonflip) == 1 and T2[(1 - nonflip[0], u, v)] == 'F',
                          "P_1 outside traversals")
print(f"Part 2: families of traversals with both phases: {n_mixed} with both "
      f"directions, of which consistent: {n_mixed_cons}; {n_single} with one "
      f"direction, of which consistent: {n_single_cons}")
print(f"Part 2b/3: on every consistent one-direction family the value of P_1 "
      f"(LR) or P_4 (RL) before a traversal is fixed by the phase and opposite "
      f"in the two phases, and the claim on P_1 outside traversals holds: {ok}")

# ---- Part 4: the four lifted moves ----------------------------------------
cnt = 0
for n, xi, eta, base in outer_frames():
    for (a, u, v, d) in BITS:
        g1 = list(base); g1[1:5] = [a, u, v, d]
        confs, D = run(g1, [1, 2, 3, 4])
        g5 = confs[-1]
        # a traversal of the other phase: block (1-a, 1-u, 1-v, d'), any outer
        for d2 in (0, 1):
            h1 = list(base); h1[1:5] = [1 - a, 1 - u, 1 - v, d2]
            _, D2 = run(h1, [1, 2, 3, 4])
            E = dict(D)
            for k, e in D2.items():
                if k[0] == 2:              # only P_2's entries are used
                    check(E.get(k, e) == e, "phases inconsistent at P_2")
                    E[k] = e
            cur = list(g1); cur[2] ^= 1    # g_1^*
            U = None
            for step, mv in enumerate((3, 2, 4, 1)):
                check(E.get((mv, ctx(cur, mv))) == 'F',
                      f"lift move {step+1} of P_{mv} is not a forced flip entry")
                cur[mv] ^= 1
                if step == 1:
                    U = tuple(cur)
                    priv = [i for i in (1, 4) if E.get((i, ctx(cur, i))) == 'F']
                    check(priv == [1, 4], "U: P_1 and P_4 privileged")
                    check(U == tuple(g1[:3] + [1 - v] + g1[4:]), "U = (a,u,v',d)")
            tgt = list(g5); tgt[2] ^= 1
            check(cur == tgt, "lift ends at g_5^*")
            cnt += 1
        # mirror image (RL traversal, P_3 flipped, moves P_2, P_3, P_1, P_4)
        confs, D = run(g1, [4, 3, 2, 1])
        g5 = confs[-1]
        for a2 in (0, 1):
            h1 = list(base); h1[1:5] = [a2, 1 - u, 1 - v, 1 - d]
            _, D2 = run(h1, [4, 3, 2, 1])
            E = dict(D)
            for k, e in D2.items():
                if k[0] == 3:
                    check(E.get(k, e) == e, "phases inconsistent at P_3")
                    E[k] = e
            cur = list(g1); cur[3] ^= 1
            for step, mv in enumerate((2, 3, 1, 4)):
                check(E.get((mv, ctx(cur, mv))) == 'F', "mirror lift move")
                cur[mv] ^= 1
                if step == 1:
                    priv = [i for i in (1, 4) if E.get((i, ctx(cur, i))) == 'F']
                    check(priv == [1, 4], "mirror U")
            tgt = list(g5); tgt[3] ^= 1
            check(cur == tgt, "mirror lift ends at g_5 with P_3 flipped")
            cnt += 1
print(f"Part 4: {cnt} lifted traversals (n = 5..8; LR and mirrored): each of "
      f"the four moves is a forced flip entry, the walk ends at g_5^*, and U "
      f"has the two privileged processors P_1 and P_4: {ok}")

# ---- Part 5: index facts ---------------------------------------------------
for n in range(5, 201):
    for j in range(n):
        sees2 = 2 in ((j - 1) % n, j, (j + 1) % n)
        check(sees2 == (j in (1, 2, 3)), f"context of P_{j} at n={n}")
    check(len({0, 1, 2, 3, 4}) == 5 and 5 % n not in (1, 2, 3, 4), "indices")
print(f"Part 5: for 5 <= n <= 200 the processors that see coordinate 2 are "
      f"exactly P_1, P_2, P_3, and P_5 is not in the block: {ok}")
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
