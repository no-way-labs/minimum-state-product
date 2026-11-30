"""Candidate good cycles below the reference product whose lifted-defect graph is acyclic.

The statement tested (conj:tsided of v1.1 of the paper, and the Lean declaration
peelTube_nonempty_small_n) says: for n in {5, 6, 7, 8}, on every candidate good
cycle (def:record) on a state vector with product below 32 * 3^(n-4), the
lifted-defect graph (def:lifted) of (gc, detOf(gc)) without its c_self edges
contains a directed cycle.  This script

  1. takes two cycles found by a random search during the audit of v1.2
     (A at n = 6, B at n = 7), runs a seeded random search of its own, and
     collects every cycle of the sample whose lifted-defect graph is acyclic;
  2. checks each collected cycle three ways: with the implementation in this
     file (written from def:record and def:lifted), with detlib.py of this
     directory, and with build_lifted_graph + solve_circulation_lp of the
     corpus driver (wave 4; needs numpy and scipy);
  3. reports, on the whole random sample, how often the lifted-defect graph
     and the T+sided subgraph contain a directed cycle and how often the sink
     kernel (Axis C) is nonempty.

The random search is a randomized depth-first search for a closed sequence of
distinct configurations with single-site steps, a consistent dictionary and
every processor moving; state vectors are drawn uniformly from the ordered
vectors with entries 2..6 and product below 32 * 3^(n-4), n from (5, 6, 6, 7).
It is seeded and has no time limit, so a rerun gives the same output.

Usage: python3.13 -B tsided_counterexamples.py [attempts] > tsided_counterexamples.out
Writes tsided_counterexamples.json (the collected cycles).
"""
import importlib.util
import itertools
import json
import math
import os
import random
import sys
from collections import Counter, deque

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402

SEED = 20261130
ATTEMPTS = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
BREF = {5: 96, 6: 288, 7: 864, 8: 2592}

AUDIT_CYCLES = [
    ('A', (3, 2, 3, 3, 2, 2),
     '012110 010110 010010 012010 011010 011210 011200 011201 211201 211200 111200 101200 '
     '100200 100000 101000 102000 102200 102100 102110 102111 202111 202110 002110'),
    ('B', (3, 3, 2, 3, 3, 2, 2),
     '0110211 0110201 0110200 2110200 2210200 0210200 1210200 1010200 1000200 1002200 '
     '1002000 1002100 1002110 1002111 2002111 2202111 1202111 0202111 0102111 0112111 '
     '0111111 0111011 0110011'),
]


# ---------------------------------------------------------------- own implementation
def sub(x, p, b):
    return x[:p] + (b,) + x[p + 1:]


def own_det(gc):
    """detOf(gc) and the number of contexts that receive two values."""
    L, n = len(gc), len(gc[0])
    det, bad = {}, 0
    for k in range(L):
        c, d = gc[k], gc[(k + 1) % L]
        for p in range(n):
            key = (p, c[p - 1], c[p], c[(p + 1) % n])
            if det.setdefault(key, d[p]) != d[p]:
                bad += 1
    return det, bad


def own_candidate(ms, gc):
    """def:record: closed sequence of distinct configurations of the state vector,
    single-site steps, every processor moves, detOf single-valued."""
    L, n = len(gc), len(ms)
    if any(len(c) != n or any(not 0 <= c[i] < ms[i] for i in range(n)) for c in gc):
        return False
    if len(set(gc)) != L:
        return False
    movers = set()
    for k in range(L):
        diff = [i for i in range(n) if gc[k][i] != gc[(k + 1) % L][i]]
        if len(diff) != 1:
            return False
        movers.add(diff[0])
    return movers == set(range(n)) and own_det(gc)[1] == 0


def own_lifted(gc, det):
    """def:lifted.  Returns (vertices, projection, edges as (tail, head, type))."""
    L, n = len(gc), len(gc[0])
    on = set(gc)
    vals = [sorted({c[q] for c in gc}) for q in range(n)]
    verts, proj, least = [], {}, {}
    for k in range(L):
        for q in range(n):
            for a in vals[q]:
                x = sub(gc[k], q, a)
                if a != gc[k][q] and x not in on:
                    verts.append((k, q, a))
                    proj[(k, q, a)] = x
                    least.setdefault(x, (k, q, a))
    edges = []
    for v in verts:
        k, q, a = v
        x = proj[v]
        for p in range(n):
            b = det.get((p, x[p - 1], x[p], x[(p + 1) % n]))
            if b is None or b == x[p]:
                continue
            x2 = sub(x, p, b)
            if x2 in on:
                continue
            d = (p - q) % n
            if d in (0, 1, n - 1):
                w = least.get(x2)
                if w is None:
                    continue
                typ = ('c_self', 'c_right', None, 'c_left')[d if d < 2 else 3]
            else:
                w = ((k + 1) % L, q, a)
                assert proj.get(w) == x2
                typ = 'transport'
            edges.append((v, w, typ))
    return verts, proj, edges


def has_cycle(nodes, arcs):
    """Kahn's algorithm: True when the digraph has a directed cycle."""
    indeg = {v: 0 for v in nodes}
    out = {v: [] for v in nodes}
    for s, t in arcs:
        out[s].append(t)
        indeg[t] += 1
    queue = deque(v for v in nodes if indeg[v] == 0)
    seen = 0
    while queue:
        v = queue.popleft()
        seen += 1
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                queue.append(w)
    return seen < len(indeg)


def forced_succ(x, det):
    n = len(x)
    res = []
    for p in range(n):
        b = det.get((p, x[p - 1], x[p], x[(p + 1) % n]))
        if b is not None and b != x[p]:
            res.append(sub(x, p, b))
    return res


def own_sink_kernel(ms, gc, det):
    """Size of the sink kernel of the forced-NG digraph, and the number of
    non-good configurations."""
    on = set(gc)
    succ = {}
    for x in itertools.product(*[range(m) for m in ms]):
        if x not in on:
            succ[x] = [y for y in forced_succ(x, det) if y not in on]
    alive = set(succ)
    pred = {x: [] for x in succ}
    cnt = {}
    for x, ys in succ.items():
        cnt[x] = len(ys)
        for y in ys:
            pred[y].append(x)
    queue = deque(x for x in alive if cnt[x] == 0)
    while queue:
        x = queue.popleft()
        if x not in alive:
            continue
        alive.discard(x)
        for w in pred[x]:
            cnt[w] -= 1
            if cnt[w] == 0 and w in alive:
                queue.append(w)
    return len(alive), len(succ)


def analyse(ms, gc):
    det, bad = own_det(gc)
    verts, proj, edges = own_lifted(gc, det)
    tube = set(proj.values())
    res = {
        'candidate': own_candidate(ms, gc),
        'nV': len(verts), 'nE': len(edges),
        'types': dict(sorted(Counter(t for _, _, t in edges).items())),
        'cycle_in_G': has_cycle(verts, [(s, t) for s, t, _ in edges]),
        'cycle_in_T_sided': has_cycle(verts, [(s, t) for s, t, ty in edges if ty != 'c_self']),
        'tube': len(tube),
        'cycle_in_forced_graph_on_T': has_cycle(
            tube, [(x, y) for x in tube for y in forced_succ(x, det) if y in tube]),
    }
    res['sk'], res['ng'] = own_sink_kernel(ms, gc, det)
    return res


def canon(seq):
    """Least representative of a cycle under rotation and reflection of the ring,
    renaming of the states of each processor and choice of the starting step."""
    L, n = len(seq), len(seq[0])
    best = None
    for refl in (0, 1):
        for rot in range(n):
            perm = [((-i if refl else i) + rot) % n for i in range(n)]
            tr = [tuple(c[perm[i]] for i in range(n)) for c in seq]
            for sh in range(L):
                maps = [{} for _ in range(n)]
                o = tuple(tuple(maps[i].setdefault(tr[(sh + j) % L][i], len(maps[i]))
                                for i in range(n)) for j in range(L))
                if best is None or o < best:
                    best = o
    return best


# ---------------------------------------------------------------- random search
def rand_cycle(ms, rng, max_len, node_budget):
    n = len(ms)
    start = tuple(rng.randrange(m) for m in ms)
    path, on, det, moved, nodes = [start], {start}, {}, Counter(), [0]

    def rec():
        nodes[0] += 1
        if nodes[0] > node_budget or len(path) > max_len:
            return None
        c = path[-1]
        moves = [(p, b) for p in range(n) for b in range(ms[p]) if b != c[p]]
        rng.shuffle(moves)
        for p, b in moves:
            c2 = sub(c, p, b)
            closing = c2 == start
            if c2 in on and not closing:
                continue
            if closing and (len(path) < 2 * n or any(moved[i] == 0 for i in range(n) if i != p)):
                continue
            ent = [((i, c[i - 1], c[i], c[(i + 1) % n]), c2[i]) for i in range(n)]
            if any(det.get(key, val) != val for key, val in ent):
                continue
            fresh = [key for key, _ in ent if key not in det]
            for key, val in ent:
                det[key] = val
            if closing:
                return list(path)
            path.append(c2)
            on.add(c2)
            moved[p] += 1
            found = rec()
            if found:
                return found
            path.pop()
            on.discard(c2)
            moved[p] -= 1
            for key in fresh:
                del det[key]
        return None

    return rec()


def longest_ternary_run(ms):
    """Longest cyclic run of entries equal to 3 (the subclass of app:lndsc-topo is run <= 1)."""
    n = len(ms)
    if all(m == 3 for m in ms):
        return n
    best = 0
    for i in range(n):
        k = 0
        while ms[(i + k) % n] == 3:
            k += 1
        best = max(best, k)
    return best


def load_wave4():
    try:
        sys.path.insert(0, os.path.join(ROOT, 'docs'))
        import verifier  # noqa: F401
        import verify_witnesses  # noqa: F401
        spec = importlib.util.spec_from_file_location(
            'wave4', os.path.join(ROOT, 'probes', 'topo_revival', 'wave4',
                                  'probe_wave4_combined_2026-05-03.py'))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    except Exception as exc:  # numpy or scipy missing
        print('corpus driver not loaded:', repr(exc))
        return None


def three_way(name, ms, gc, wave4):
    ms, n = list(ms), len(ms)
    prod = math.prod(ms)
    own = analyse(tuple(ms), gc)
    print('cycle %s: n = %d, state vector %s, product %d < %d, L = %d'
          % (name, n, tuple(ms), prod, BREF[n], len(gc)))
    print('  own implementation: candidate good cycle %s; %d vertices, %d edges %s'
          % (own['candidate'], own['nV'], own['nE'], own['types']))
    print('    directed cycle in the lifted-defect graph: %s; in the T+sided subgraph: %s'
          % (own['cycle_in_G'], own['cycle_in_T_sided']))
    print('    tube T: %d configurations; directed cycle in the forced graph on T: %s'
          % (own['tube'], own['cycle_in_forced_graph_on_T']))
    print('    sink kernel: %d of %d non-good configurations' % (own['sk'], own['ng']))
    det, _ = own_det(gc)
    one_mover = all(len(forced_succ(c, det)) == 1 for c in gc)
    print('    every configuration of the cycle has exactly one forced move under detOf: %s' % one_mover)
    ok_d, _ = D.is_candidate_cycle(ms, gc)
    det_d, conf = D.det_of(gc)
    V, proj, E = D.lifted_graph(ms, gc, det_d)
    order = D.topological_order(len(V), E)
    ax = D.axis_c(ms, gc, det_d)
    same = [tuple(v) for v in V] == own_lifted(gc, det)[0] and \
        sorted((V[i], V[j], t) for i, j, t, _ in E) == sorted(own_lifted(gc, det)[2])
    print('  detlib.py: is_candidate_cycle %s, %d dictionary conflicts, same graph as above: %s'
          % (ok_d, conf, same))
    print('    find_directed_cycle: %s; topological order found and verified: %s; sink kernel %d'
          % (D.find_directed_cycle(len(V), E), order is not None and D.check_order_certificate(E, order),
             ax['sk_size']))
    ok = (own['candidate'] and ok_d and conf == 0 and same and prod < BREF[n]
          and not own['cycle_in_G'] and not own['cycle_in_T_sided']
          and not own['cycle_in_forced_graph_on_T'] and one_mover
          and D.find_directed_cycle(len(V), E) is None and order is not None
          and D.check_order_certificate(E, order) and ax['sk_size'] == own['sk'])
    if wave4 is not None:
        rec = {'ms': ms, 'n': n, 'cycle': [list(c) for c in gc], 'movers': D.movers_of(gc),
               'det': det_d, 'L': len(gc)}
        V4, E4, _ = wave4.build_lifted_graph(rec, log_other=True)
        lp = wave4.solve_circulation_lp(len(V4), E4)
        same4 = [tuple(v) for v in V4] == V and \
            [(s, t, ty) for s, t, ty in E4] == [(i, j, ty) for i, j, ty, _ in E]
        print('  corpus driver (wave 4): same vertex and edge lists as detlib: %s; LP feasible: %s'
              % (same4, lp['feasible']))
        ok = ok and same4 and not lp['feasible']
    print('  longest cyclic run of entries 3 in the state vector: %d' % longest_ternary_run(ms))
    print('  verdict: %s' % ('counterexample confirmed' if ok else 'NOT CONFIRMED'))
    return ok, own


def main():
    wave4 = load_wave4()
    collected = []
    for name, ms, text in AUDIT_CYCLES:
        gc = [tuple(int(ch) for ch in w) for w in text.split()]
        collected.append({'name': name, 'ms': ms, 'cycle': gc,
                          'origin': 'random search of the v1.2 audit'})

    sys.setrecursionlimit(10000)
    rng = random.Random(SEED)
    vecs = {n: [v for v in itertools.product(range(2, 7), repeat=n) if math.prod(v) < BREF[n]]
            for n in (5, 6, 7)}
    seen = set()
    stats = {n: Counter() for n in (5, 6, 7)}
    found = 0
    for attempt in range(ATTEMPTS):
        n = rng.choice((5, 6, 6, 7))
        ms = rng.choice(vecs[n])
        gc = rand_cycle(ms, rng, rng.choice((16, 24, 34, 48)), 3000)
        if not gc or (ms, tuple(gc)) in seen:
            continue
        seen.add((ms, tuple(gc)))
        r = analyse(ms, gc)
        assert r['candidate']
        assert r['cycle_in_G'] == r['cycle_in_forced_graph_on_T']      # lem:lift-projection
        assert r['sk'] > 0 or not r['cycle_in_G']                      # C1 feasible implies Axis C fires
        s = stats[n]
        s['cycles'] += 1
        s['cycle in lifted-defect graph'] += r['cycle_in_G']
        s['cycle in T+sided subgraph'] += r['cycle_in_T_sided']
        s['sink kernel nonempty'] += r['sk'] > 0
        if not r['cycle_in_T_sided']:
            found += 1
            collected.append({'name': 'S%d' % found, 'ms': ms, 'cycle': gc,
                              'origin': 'this script, seed %d, attempt %d' % (SEED, attempt)})

    print('=== 1. random sample: seed %d, %d attempts ===' % (SEED, ATTEMPTS))
    print('distinct (state vector, sequence) pairs, all candidate good cycles with product below 32*3^(n-4):')
    for n in (5, 6, 7):
        s = stats[n]
        print('  n = %d: %d cycles; directed cycle in the lifted-defect graph on %d; '
              'in the T+sided subgraph on %d; sink kernel nonempty on %d'
              % (n, s['cycles'], s['cycle in lifted-defect graph'],
                 s['cycle in T+sided subgraph'], s['sink kernel nonempty']))
    tot = sum(s['cycles'] for s in stats.values())
    print('  total: %d cycles; T+sided subgraph acyclic on %d; sink kernel nonempty on %d'
          % (tot, tot - sum(s['cycle in T+sided subgraph'] for s in stats.values()),
             sum(s['sink kernel nonempty'] for s in stats.values())))
    print()
    print('=== 2. cycles with an acyclic lifted-defect graph, each checked three ways ===')
    all_ok = True
    out = []
    for c in collected:
        ok, own = three_way(c['name'], c['ms'], c['cycle'], wave4)
        all_ok = all_ok and ok
        out.append({'name': c['name'], 'origin': c['origin'], 'n': len(c['ms']), 'ms': list(c['ms']),
                    'product': math.prod(c['ms']), 'reference_product': BREF[len(c['ms'])],
                    'L': len(c['cycle']), 'longest_ternary_run': longest_ternary_run(c['ms']), 'n_vertices': own['nV'], 'n_edges': own['nE'],
                    'edge_types': own['types'], 'sink_kernel': own['sk'], 'n_non_good': own['ng'],
                    'cycle': [list(x) for x in c['cycle']]})
        print()
    with open(os.path.join(HERE, 'tsided_counterexamples.json'), 'w') as fh:
        json.dump(out, fh, indent=1)
        fh.write('\n')
    classes = {}
    for c in collected:
        classes.setdefault(canon(c['cycle']), []).append(c['name'])
    print('classes under rotation and reflection of the ring, renaming of states and choice of start: %d %s'
          % (len(classes), sorted(classes.values())))
    print('cycles on a state vector with longest cyclic run of entries 3 at most 1: %s'
          % [c['name'] for c in collected if longest_ternary_run(c['ms']) <= 1])
    print('%d cycles written to tsided_counterexamples.json; all confirmed: %s' % (len(out), all_ok))


if __name__ == '__main__':
    main()
