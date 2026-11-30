"""Recomputes the verdicts of both detectors on the 97 corpus records from the
definitions printed in the companion note (detlib.py) and compares every number with the
values stored in corpus_canonical.json.  Standard library only.

Input : corpus_cycles.json (this directory), corpus_canonical.json, corpus.json,
        docs/lean_docs/topo_revival/wave{3,4,5,6}/*.json (stored LP statistics).
Output: check_corpus.out (this text), check_corpus.json (one row per record),
        lp_certificates.json (a directed cycle or a topological order per record).

Usage : python3 check_corpus.py > check_corpus.out
"""
import hashlib
import itertools
import json
import os
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402


def J(p):
    return json.load(open(os.path.join(ROOT, p)))


def Bn(n):
    return 32 * 3 ** (n - 4) if 5 <= n <= 8 else 4 * 3 ** (n - 2)


def hist(edges):
    return dict(Counter(e[2] for e in edges))


def h8(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


canon = J('corpus_canonical.json')
recs = canon['records']
cyc_recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
assert [r['id'] for r in cyc_recs] == [r['id'] for r in recs] == list(range(1, 98))

print('=' * 20, '1. records')
print('records', len(recs), '| by class', dict(Counter(r['class'] for r in recs)))
print('by (class, n)', sorted(Counter((r['class'], r['n']) for r in recs).items()))
cand = [r for r in recs if r['class'] in ('sub', 'sub_n9table7')]
valid = [r for r in recs if r['class'] in ('at_smallN', 'at_clb')]
print('candidate records', len(cand), '| valid-system records', len(valid))
print('every candidate record has product < B_n:', all(r['product'] < Bn(r['n']) for r in cand))
print('stored LP verdicts: feasible', sum(r['lp_feasible'] for r in recs), 'infeasible', sum(not r['lp_feasible'] for r in recs),
      '| by class', sorted(Counter((r['class'], r['lp_feasible']) for r in recs).items()))
print('stored Axis C verdicts: fires', sum(r['axc_sk_nonempty'] for r in recs), 'silent', sum(not r['axc_sk_nonempty'] for r in recs),
      '| by class', sorted(Counter((r['class'], r['axc_sk_nonempty']) for r in recs).items()))
print('source field of the records:', dict(Counter(r['source'] for r in recs)))

print()
print('=' * 20, '2. lifted-defect graph from the printed definition, all 97 records')
rows = []
certs = []
agg = Counter()
tot_edges = Counter()
mover_stat = Counter()
for cr, yc in zip(recs, cyc_recs):
    ms = cr['ms']
    n = cr['n']
    cyc = [tuple(c) for c in yc['cycle']]
    ok, rep = D.is_candidate_cycle(ms, cyc)
    det_cycle, _ = D.det_of(cyc)
    is_valid = cr['class'] in ('at_smallN', 'at_clb')
    if is_valid:
        delta = {tuple(e[:4]): e[4] for e in yc['table']}
        assert all(delta.get(k) == v for k, v in det_cycle.items()), 'table does not extend detOf'
        assert len(delta) == D.n_rule_entries(ms), 'table is not total'
    else:
        delta = det_cycle
    V, proj, E = D.lifted_graph(ms, cyc, delta)
    nv = len(V)
    dic = D.find_directed_cycle(nv, E)
    order = D.topological_order(nv, E)
    assert (dic is None) == (order is not None)
    if dic is not None:
        assert D.check_cycle_certificate(nv, E, dic)
        certs.append({'id': cr['id'], 'verdict': 'feasible', 'directed_cycle': [list(V[i]) for i in dic]})
    else:
        assert D.check_order_certificate(E, order)
        certs.append({'id': cr['id'], 'verdict': 'infeasible', 'topological_order': order})
    # covering property: out-edges of v <-> forced moves of pi(v) inside the tube, one for each
    tube, TE = D.tube_forced_graph(ms, cyc, delta)
    tidx = {x: i for i, x in enumerate(tube)}
    tsucc = defaultdict(list)
    for i, j in TE:
        tsucc[i].append(j)
    cover_ok = True
    out_by_v = defaultdict(list)
    for i, j, typ, p in E:
        out_by_v[i].append(tidx[proj[V[j]]])
    for i, v in enumerate(V):
        if sorted(out_by_v[i]) != sorted(tsucc[tidx[proj[v]]]):
            cover_ok = False
    tube_cycle = D.find_directed_cycle(len(tube), TE) is not None
    # every configuration of T has one vertex for each step at Hamming distance 1 from it, and no other
    lifts = Counter(proj[v] for v in V)
    lifts_ok = all(lifts[x] == sum(1 for c in cyc if sum(1 for i in range(n) if c[i] != x[i]) == 1) for x in tube)
    agg['one vertex per step at Hamming distance 1'] += lifts_ok
    E_ns = [e for e in E if e[2] != 'c_self']
    E_t = [e for e in E if e[2] == 'transport']
    mov = D.movers_of(cyc)
    fired_by_mover = sum(1 for (i, j, typ, p) in E if p == mov[V[i][0]])
    k_plus_1 = sum(1 for (i, j, typ, p) in E if V[j][0] == (V[i][0] + 1) % len(cyc))
    # vertices by the position of mov_k relative to the defect coordinate q, and whether mov_k fires an edge there
    has_mover_edge = {i for (i, j, typ, p) in E if p == mov[V[i][0]]}
    for i, (k, q, a) in enumerate(V):
        rel = (mov[k] - q) % n
        cls = 'mov_k = q' if rel == 0 else ('mov_k = q+1' if rel == 1 else ('mov_k = q-1' if rel == n - 1 else 'mov_k not adjacent to q'))
        mover_stat[cls] += 1
        mover_stat[cls + ', edge fired by mov_k'] += (i in has_mover_edge)
    row = {
        'id': cr['id'], 'class': cr['class'], 'n': n, 'ms': ms, 'L': cr['L'], 'product': cr['product'],
        'candidate_cycle_ok': ok, 'dictionary': 'full table' if is_valid else 'detOf(gc)',
        'dictionary_entries': len(delta), 'rule_entries': D.n_rule_entries(ms),
        'detOf_entries': len(det_cycle),
        'nV': nv, 'nE': len(E), 'edge_types': hist(E),
        'directed_cycle': dic is not None, 'stored_lp_feasible': cr['lp_feasible'],
        'covering_property': cover_ok, 'tube_configurations': len(tube), 'tube_forced_edges': len(TE),
        'tube_forced_directed_cycle': tube_cycle,
        'directed_cycle_without_c_self': D.find_directed_cycle(nv, E_ns) is not None,
        'directed_cycle_transport_only': D.find_directed_cycle(nv, E_t) is not None,
        'edges_fired_by_mov_k': fired_by_mover, 'edges_with_target_step_k_plus_1': k_plus_1,
    }
    agg['candidate_cycle_ok'] += ok
    agg['nV == stored nV_lift'] += (nv == cr['nV_lift'])
    agg['nE == stored nE_lift'] += (len(E) == cr['nE_lift'])
    agg['edge types == stored edge_type_hist'] += (hist(E) == cr['edge_type_hist'])
    agg['directed cycle == stored lp_feasible'] += ((dic is not None) == cr['lp_feasible'])
    agg['covering property'] += cover_ok
    agg['directed cycle == directed cycle of forced moves in the tube'] += ((dic is not None) == tube_cycle)
    tot_edges['edges'] += len(E)
    tot_edges['fired by mov_k'] += fired_by_mover
    tot_edges['target step k+1'] += k_plus_1
    for t, c in hist(E).items():
        tot_edges[t] += c
    if is_valid:
        V2, proj2, E2 = D.lifted_graph(ms, cyc, det_cycle)
        row['with_detOf_only'] = {'nE': len(E2), 'directed_cycle': D.find_directed_cycle(len(V2), E2) is not None}
    rows.append(row)
for k, v in agg.items():
    print('  %-62s %d of %d' % (k, v, len(recs)))
print('  edges in the 97 graphs:', dict(tot_edges))
print('  vertices in the 97 graphs:', sum(r['nV'] for r in rows), '| by position of mov_k:', dict(sorted(mover_stat.items())))
by_cls = Counter((r['class'], r['directed_cycle']) for r in rows)
print('  directed cycle by class:', sorted(by_cls.items()))
print('  feasible', sum(r['directed_cycle'] for r in rows), 'infeasible', sum(not r['directed_cycle'] for r in rows))
print('  directed cycle without c_self edges, by (class, with all edges, without c_self):',
      sorted(Counter((r['class'], r['directed_cycle'], r['directed_cycle_without_c_self']) for r in rows).items()))
print('  directed cycle with transport edges only:', sum(r['directed_cycle_transport_only'] for r in rows), 'of', len(rows))
c29 = J('corpus.json')['records']
ids29 = [r['id'] for r in c29]
print('  corpus.json: %d records; identical to the records of corpus_canonical.json with the same id: %s'
      % (len(c29), all(all(recs[r['id'] - 1].get(k) == v for k, v in r.items()) for r in c29)))
print('  edges over the 29 records of corpus.json:', sum(rows[i - 1]['nE'] for i in ids29),
      '| over the 19 candidate records among them:', sum(rows[i - 1]['nE'] for i in ids29 if rows[i - 1]['class'] == 'sub'))
core = [r for r in rows if r['class'] == 'sub' and r['n'] <= 7]
sh = [r['edge_types'].get('c_self', 0) / r['nE'] for r in core]
print('  c_self share of the edges, 19 core records: max %.4f (%s)' % (max(sh), max(core, key=lambda r: r['edge_types'].get('c_self', 0) / r['nE'])['ms']))
sh87 = [r['edge_types'].get('c_self', 0) / r['nE'] for r in rows if r['class'].startswith('sub')]
print('  c_self share of the edges, 87 candidate records: max %.4f' % max(sh87))
print('  valid-system records, edges with the full table / with detOf(gc) only, and verdicts:')
for r in rows:
    if 'with_detOf_only' in r:
        print('     id %2d %-9s n=%2d %s  full table: nE %d cycle %s | detOf only: nE %d cycle %s'
              % (r['id'], r['class'], r['n'], tuple(r['ms']), r['nE'], r['directed_cycle'],
                 r['with_detOf_only']['nE'], r['with_detOf_only']['directed_cycle']))

print()
print('=' * 20, '3. Axis C (sink kernel of the forced-NG digraph), all 97 records')
agg = Counter()
for cr, yc, row in zip(recs, cyc_recs, rows):
    ms = cr['ms']
    cyc = [tuple(c) for c in yc['cycle']]
    det_cycle, _ = D.det_of(cyc)
    is_valid = cr['class'] in ('at_smallN', 'at_clb')
    delta = {tuple(e[:4]): e[4] for e in yc['table']} if is_valid else det_cycle
    a = D.axis_c(ms, cyc, delta)
    row['axis_c'] = a
    st = cr['axc_scc']
    same = (a['n_ng'] == cr['axc_n_ng'] and a['n_edges'] == cr['axc_n_edges'] and a['misses'] == cr['axc_det_partial_misses']
            and a['sk_size'] == cr['axc_sk_size'] and a['fires'] == cr['axc_sk_nonempty']
            and round(a['sk_size'] / max(a['n_ng'], 1), 4) == cr['axc_sk_frac']
            and a['n_scc'] == st.get('n_scc') and a['largest_scc'] == st.get('largest_scc_size')
            and (st.get('n_nontrivial_scc') is None or st.get('n_nontrivial_scc') == a['n_nontrivial_scc']))
    agg['all stored Axis C numbers reproduced'] += same
    agg['fires == stored axc_sk_nonempty'] += (a['fires'] == cr['axc_sk_nonempty'])
    if is_valid:
        b = D.axis_c(ms, cyc, det_cycle, with_scc=False)
        row['axis_c_detOf_only'] = b
    row['lp_feasible_implies_fires'] = (not row['directed_cycle']) or a['fires']
for k, v in agg.items():
    print('  %-62s %d of %d' % (k, v, len(recs)))
print('  fires by class:', sorted(Counter((r['class'], r['axis_c']['fires']) for r in rows).items()))
print('  directed cycle of the lifted graph and sink kernel empty:', sum(1 for r in rows if r['directed_cycle'] and not r['axis_c']['fires']))
print('  Axis C fires and lifted graph acyclic:', [(r['id'], tuple(r['ms']), r['L']) for r in rows if r['axis_c']['fires'] and not r['directed_cycle']])
print('  valid-system records, sink kernel with detOf(gc) only (entries kept of rule entries; misses; size):')
for r in rows:
    if 'axis_c_detOf_only' in r:
        b = r['axis_c_detOf_only']
        print('     id %2d %-9s n=%2d %s  detOf entries %d of %d (removed %d) | misses %d | forced edges %d | SK size %d'
              % (r['id'], r['class'], r['n'], tuple(r['ms']), r['detOf_entries'], r['rule_entries'],
                 r['rule_entries'] - r['detOf_entries'], b['misses'], b['n_edges'], b['sk_size']))
print('  n = 9 candidate records:')
for r in rows:
    if r['class'] == 'sub_n9table7':
        a = r['axis_c']
        ms = r['ms']
        nb = [i for i in range(9) if ms[i] == 2]
        adj = sum(1 for i in range(9) if ms[i] == 2 and ms[(i + 1) % 9] == 2)
        gaps = [((nb[(j + 1) % len(nb)] - nb[j]) % 9) or 9 for j in range(len(nb))]
        between = [[ms[(nb[j] + t) % 9] for t in range(1, gaps[j])] for j in range(len(nb))]
        print('     id %2d %s L %d LP %s | binaries %d adjacent pairs %d min gap %d between %s'
              % (r['id'], tuple(ms), r['L'], 'feasible' if r['directed_cycle'] else 'infeasible', len(nb), adj, min(gaps), between))
        print('          |NG| %d |SK| %d ratio %.4f nontrivial SCCs %d largest SCC %d | detOf entries %d of %d rule entries = %.1f%% | L/(n*product) = %.4f%%'
              % (a['n_ng'], a['sk_size'], a['sk_size'] / a['n_ng'], a['n_nontrivial_scc'], a['largest_scc'],
                 r['detOf_entries'], r['rule_entries'], 100.0 * r['detOf_entries'] / r['rule_entries'],
                 100.0 * r['L'] / (r['n'] * r['product'])))

print()
print('=' * 20, '4. how many distinct cycles')
cand_rows = [(r, [tuple(c) for c in y['cycle']]) for r, y in zip(rows, cyc_recs) if r['class'].startswith('sub')]


def canon_rot(cyc):
    i = cyc.index(min(cyc))
    return tuple(cyc[i:] + cyc[:i])


groups = defaultdict(list)
groups_rot = defaultdict(list)
for r, cyc in cand_rows:
    groups[(r['n'], tuple(cyc))].append(r['id'])
    groups_rot[(r['n'], canon_rot(cyc))].append(r['id'])
print('  candidate records:', len(cand_rows))
print('  distinct configuration sequences:', len(groups), '| up to the starting point of the sequence:', len(groups_rot))
print('  groups of records that carry one and the same sequence:', sorted([v for v in groups.values() if len(v) > 1], key=lambda v: (-len(v), v)))
unused = [r['id'] for r, cyc in cand_rows if any(len({c[i] for c in cyc}) < r['ms'][i] for i in range(r['n']))]
print('  candidate records whose cycle leaves a state of some site unused:', len(unused))
binary = [r['id'] for r, cyc in cand_rows if all(len({c[i] for c in cyc}) == 2 for i in range(r['n']))]
print('  candidate records whose cycle uses two states at every site:', len(binary), binary)
for nn in (5, 6, 7, 8, 9):
    g = {k for k in groups if k[0] == nn}
    print('     n = %d: %d records, %d distinct sequences' % (nn, sum(1 for r, _ in cand_rows if r['n'] == nn), len(g)))
feas_seq = {(r['n'], tuple(cyc)) for r, cyc in cand_rows if r['directed_cycle']}
infeas_seq = {(r['n'], tuple(cyc)) for r, cyc in cand_rows if not r['directed_cycle']}
print('  LP-feasible candidate records: %d, distinct sequences %d | LP-infeasible candidate records: %d, distinct sequences %d'
      % (sum(1 for r, _ in cand_rows if r['directed_cycle']), len(feas_seq),
         sum(1 for r, _ in cand_rows if not r['directed_cycle']), len(infeas_seq)))
core_seq = {(r['n'], tuple(cyc)) for r, cyc in cand_rows if r['n'] <= 7}
print('  19 core records (n <= 7): distinct sequences', len(core_seq))
one_verdict = all(len({rows[i - 1]['directed_cycle'] for i in v}) == 1 and len({rows[i - 1]['nE'] for i in v}) == 1 for v in groups.values())
print('  records with one sequence have one lifted graph size and one LP verdict:', one_verdict)
one_sk = all(len({rows[i - 1]['axis_c']['sk_size'] for i in v}) == 1 for v in groups.values())
print('  records with one sequence have one sink-kernel size:', one_sk,
      '| sizes in the groups of more than one record:', [(v[0], v[-1], rows[v[0] - 1]['axis_c']['sk_size']) for v in groups.values() if len(v) > 1])
print('  valid-system records whose cycle leaves a state unused:',
      [r['id'] for r, y in zip(rows, cyc_recs) if not r['class'].startswith('sub')
       and any(len({c[i] for c in y['cycle']}) < r['ms'][i] for i in range(r['n']))])
keys = Counter((r['n'], tuple(r['ms'])) for r in recs)
print('  records sharing (n, state vector):', [k for k, v in keys.items() if v > 1])


def rot_min(ms):
    ms = tuple(ms)
    return min(ms[i:] + ms[:i] for i in range(len(ms)))


rk = defaultdict(list)
for r in recs:
    rk[(r['n'], rot_min(r['ms']))].append((r['id'], tuple(r['ms'])))
print('  records whose state vectors are rotations of one another:', [v for v in rk.values() if len(v) > 1])
mk = defaultdict(list)
for r in recs:
    if r['class'] == 'sub' and r['n'] <= 7:
        mk[(r['n'], tuple(sorted(r['ms'])))].append(r['id'])
print('  multisets that occur twice among the 19 core records:', {k: v for k, v in mk.items() if len(v) > 1})
print('  distinct multisets among the 19 core records:', len(mk))

print()
print('=' * 20, '5. selection of the candidate records')


def ordered_tuples(n, bound):
    """All (m_0..m_{n-1}), m_i >= 2, product < bound, in lexicographic order."""
    out = []

    def rec(prefix, p):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        m = 2
        while p * m * 2 ** (n - len(prefix) - 1) < bound:
            rec(prefix + [m], p * m)
            m += 1
    rec([], 1)
    return out


def multisets(n, bound):
    return sorted({tuple(sorted(t)) for t in ordered_tuples(n, bound)})


corpus_keys = {(r['n'], tuple(r['ms'])) for r in recs}
for n in (5, 6, 7):
    lst = ordered_tuples(n, Bn(n))
    stride = max(1, len(lst) // 9)
    pick = lst[::stride][:8]
    have = [t for t in pick if (n, t) in corpus_keys]
    print('  n = %d: %d ordered state vectors with product < %d (%d multisets); stride %d; the 8 picked: %s'
          % (n, len(lst), Bn(n), len(multisets(n, Bn(n))), stride, pick))
    print('         picked vectors with a corpus record: %d; without: %s' % (len(have), [t for t in pick if (n, t) not in corpus_keys]))
    print('         corpus records at this n are exactly the picked vectors with a record:',
          {tuple(r['ms']) for r in recs if r['class'] == 'sub' and r['n'] == n} == set(have))
m8 = multisets(8, Bn(8))
c8 = [tuple(sorted(r['ms'])) for r in recs if r['class'] == 'sub' and r['n'] == 8]
print('  n = 8: multisets with product < 2592: %d; corpus candidate records at n = 8: %d; one per multiset: %s'
      % (len(m8), len(c8), sorted(c8) == m8))
print('  n = 9: candidate records by multiset:', dict(Counter(tuple(sorted(r['ms'])) for r in recs if r['class'] == 'sub_n9table7')),
      '| products at n = 9:', dict(Counter(r['product'] for r in recs if r['n'] == 9)))


def dihedral_classes(ms):
    seen = set()
    for perm in set(itertools.permutations(ms)):
        n = len(perm)
        rots = [perm[i:] + perm[:i] for i in range(n)]
        seen.add(min(rots + [tuple(reversed(x)) for x in rots]))
    return seen


for t in ((2, 2, 2, 3, 3, 3, 3, 3, 4), (2, 2, 2, 2, 3, 3, 3, 3, 6), (2, 2, 2, 2, 2, 3, 3, 3, 9)):
    print('     orderings of %s up to rotation and reflection: %d' % (t, len(dihedral_classes(t))))
print('  n = 10 records:', [(r['id'], r['class']) for r in recs if r['n'] == 10])
full = J('docs/axisc/axis_c_forced_ng_full_results.json')
print('  stored parameters of the run at n = 8 and n = 9 (docs/axisc/axis_c_forced_ng_full_results.json):',
      {k: full['parameters'][k] for k in ('n8_budget', 'n8_max_orderings', 'n9_budget', 'n9_max_orderings')})
k72 = [(r['n'], tuple(r['ms']), r['L']) for g in ('at_results', 'n8_results', 'n9_results') for r in full[g]]
ckeys = {(r['n'], tuple(r['ms']), r['L']) for r in recs}
print('  records of that file: %d; with the state vector and cycle length of a corpus record: %d; other: %s'
      % (len(k72), sum(1 for k in k72 if k in ckeys), [k for k in k72 if k not in ckeys]))
print('  meta.patch_note of corpus_canonical.json:', canon['meta'].get('patch_note'))

print()
print('=' * 20, '6. hashes')
ov = h8([{'id': r['id'], 'hash': r['hash'], 'axc': r['axc_sk_nonempty']} for r in recs])[:16]
print('  meta.overall_hash_16 =', canon['meta']['overall_hash_16'])
print('  first 16 hex digits of sha256 of the compact JSON list of {id, hash, axc} (sorted keys):', ov,
      '| equal:', ov == canon['meta']['overall_hash_16'])
print('  sha256 of the file corpus_canonical.json:', hashlib.sha256(open(os.path.join(ROOT, 'corpus_canonical.json'), 'rb').read()).hexdigest())
print('  sha256 of the file corpus.json          :', hashlib.sha256(open(os.path.join(ROOT, 'corpus.json'), 'rb').read()).hexdigest())


def rec_hash(r):
    payload = {'n': r['n'], 'ms': r['ms'], 'L': r['L'], 'product': r['product'], 'class': r['class']}
    for k in ('lp_feasible', 'axc_sk_nonempty', 'nE_lift', 'axc_n_edges'):
        if r.get(k) is not None:
            payload[k] = r[k]
    return h8(payload)[:8]


bad = [(r['id'], r['hash'], rec_hash(r)) for r in recs if rec_hash(r) != r['hash']]
print('  per-record field "hash" = first 8 hex digits of sha256 of the compact JSON object with keys n, ms, L, product, class,')
print('  lp_feasible, axc_sk_nonempty, nE_lift, axc_n_edges (sorted keys): reproduced on %d of 97; not on %s' % (97 - len(bad), bad))
for i, stored_hash, _ in bad:
    r = dict(recs[i - 1])
    r['axc_sk_nonempty'] = None
    r['axc_n_edges'] = None
    print('     record %d: the recipe without the two Axis C fields gives %s (stored %s)' % (i, rec_hash(r), stored_hash))
w4 = J('docs/lean_docs/topo_revival/wave4/phaseW4_results.json')
w4k = {(r['n'], tuple(r['ms'])): r for r in w4['corpus_all_results']}
tab_hash = {}
for r in c29:
    w = w4k[(r['n'], tuple(r['ms']))]
    obj = {'n': r['n'], 'ms': r['ms'], 'product': r['product'], 'nE_lift': w['nE_lift'], 'feasible': w['feasible'],
           'supp_edge_type_hist': w['supp_edge_type_hist'] if w['feasible'] else None}
    tab_hash[r['id']] = h8(obj)[:8]
    alt = h8({'n': r['n'], 'ms': r['ms'], 'product': r['product'], 'nE_lift': r['nE_lift'], 'feasible': r['lp_feasible'],
              'supp_edge_type_hist': r['lp_supp_edge_type_hist']})[:8]
    tab_hash[(r['id'], 'corpus.json fields')] = alt
print('  hashes of tab:corpus-full recomputed from phaseW4_results.json (null support histogram on infeasible rows):')
print('    ', [(i, tab_hash[i]) for i in ids29])
print('  rows for which the fields of corpus.json alone give the same value:', sum(1 for i in ids29 if tab_hash[i] == tab_hash[(i, 'corpus.json fields')]), 'of 29')

print()
print('=' * 20, '7. stored LP statistics (floating-point optima of the original runs)')
sub_w4 = [r for r in w4['corpus_all_results'] if r['class'] == 'sub']
print('  phaseW4_results.json: records', len(w4['corpus_all_results']), '| p05_edges_total', w4['p05_edges_total'], '| p05_other_total', w4['p05_other_total'])
pooled = Counter()
per = []
for r in sub_w4:
    pooled.update(r['supp_edge_type_hist'])
    t = sum(r['supp_edge_type_hist'].values())
    per.append([100.0 * r['supp_edge_type_hist'].get(k, 0) / t for k in ('transport', 'c_right', 'c_left', 'c_self')])
tot = sum(pooled.values())
print('  19 core records, support of the stored optimum, pooled edge counts:', dict(pooled), 'of', tot)
print('     pooled %% (transport, c_right, c_left, c_self): %s' % ['%.2f' % (100.0 * pooled.get(k, 0) / tot) for k in ('transport', 'c_right', 'c_left', 'c_self')])
print('     mean of the per-record %%: %s' % ['%.2f' % (sum(x[i] for x in per) / len(per)) for i in range(4)])
print('     records with c_self in the support:', [(r['ms'], r['supp_edge_type_hist']) for r in sub_w4 if r['supp_edge_type_hist'].get('c_self')])
print('     records with c_left in the support:', [(r['ms'], r['supp_edge_type_hist']) for r in sub_w4 if r['supp_edge_type_hist'].get('c_left')])
st = J('docs/lean_docs/topo_revival/wave6/phaseW6_t2_structure.json')
p6 = Counter()
for r in st:
    p6.update(r['edges_by_type'])
t6 = sum(p6.values())
print('  phaseW6_t2_structure.json (LP with the c_self edges deleted), 19 records, pooled flow by type:', dict(p6), 'of', t6,
      ['%s %.2f%%' % (k, 100.0 * v / t6) for k, v in sorted(p6.items())])
w6 = J('docs/lean_docs/topo_revival/wave6/phaseW6_t2_results.json')
print('  phaseW6_t2_results.json: rows', len(w6['rows']), '| feasible without c_self:', sum(r['feas_no_cself'] for r in w6['rows']))
w3 = J('docs/lean_docs/topo_revival/wave3/phaseW3_results.json')
pert = w3['perturbation']
print('  phaseW3_results.json perturbation: runs', len(pert), '| variants', dict(Counter(p['variant'] for p in pert)),
      '| records per variant', {v: len({(tuple(p['ms']), p['L']) for p in pert if p['variant'] == v}) for v in sorted({p['variant'] for p in pert})})
base = {(r['class'], tuple(r['ms']), r['L']): r['feasible'] for r in w3['v2_results']}
print('     verdicts that differ from the unperturbed run:', sum(1 for p in pert if base[(p['class'], tuple(p['ms']), p['L'])] != p['feasible']))
print('     records:', sorted({(p['class'], tuple(p['ms'])) for p in pert}))
print('     reverse_cycle entries:', len(w3['reverse_cycle']), [tuple(x['ms']) for x in w3['reverse_cycle']])
w5 = J('docs/lean_docs/topo_revival/wave5/phaseW5_results.json')
print('  phaseW5_results.json sharpness:')
for x in w5['sharpness']:
    print('     n = %d: candidate records %s | valid-system record %s' % (
        x['n'], [(tuple(s['ms']), s['product'], s['L'], 'feasible' if s['feas'] else 'infeasible') for s in x.get('sub_tests', [])],
        (tuple(x['at_test']['ms']), x['at_test']['product'], 'feasible' if x['at_test']['feas'] else 'infeasible')))
print('  phaseW5_results.json random_multiset:')
for x in w5['random_multiset']:
    print('     n = %d: attempted %d, with a cycle %d, feasible %d: %s' % (
        x['n'], x['n_attempted'], x['n_cycle_ok'], sum(1 for r in x['results'] if r['feas']),
        [(tuple(r['ms']), r['product'], r['L']) for r in x['results']]))

print()
print('=' * 20, '8. shipped certificates docs/topo_revival/farkas_certificates.json')
fk = J('docs/topo_revival/farkas_certificates.json')
print('  records', len(fk['records']), '| by class', dict(Counter(r['class'] for r in fk['records'])))
key_to_id = {(r['n'], tuple(r['ms']), r['L']): r['id'] for r in recs}
n_ok = 0
for r in fk['records']:
    cid = key_to_id.get((r['n'], tuple(r['ms']), r['L']))
    yc = cyc_recs[cid - 1]
    cyc = [tuple(c) for c in yc['cycle']]
    delta = {tuple(e[:4]): e[4] for e in yc['table']} if 'table' in yc else D.det_of(cyc)[0]
    V, proj, E = D.lifted_graph(r['ms'], cyc, delta)
    same_v = [tuple(v) for v in r['V_lift']] == V
    same_e = sorted(tuple(e) for e in r['E_lift']) == sorted((e[0], e[1]) for e in E)
    y = r['topo_order']
    order_ok = all(isinstance(t, int) and t >= 0 for t in y) and all(y[t] > y[s] for s, t in r['E_lift'])
    n_ok += (same_v and same_e and order_ok and not rows[cid - 1]['directed_cycle'])
    print('     %-8s corpus id %2d n=%2d %s L=%d |V| %d |E| %d | vertex list equal: %s | edge list equal: %s | order increases on every edge: %s'
          % (r.get('name') or r['class'], cid, r['n'], tuple(r['ms']), r['L'], len(r['V_lift']), len(r['E_lift']), same_v, same_e, order_ok))
print('  certificates that match the recomputed graph and are valid: %d of %d' % (n_ok, len(fk['records'])))
print('  LP-infeasible corpus records:', sorted(r['id'] for r in rows if not r['directed_cycle']),
      '| records of the bundle:', sorted(key_to_id[(r['n'], tuple(r['ms']), r['L'])] for r in fk['records']))

print()
print('=' * 20, '9. the edge rule printed in v1.0 and v1.1 (target at step k+1, fired by mov_k only)')


def old_rule_has_cycle(ms, cyc, delta, cycle_value_too):
    """The text of v1.1: edge (k,q,a) -> (k+1,q',a') iff pi(k+1,q',a') is obtained from
    pi(k,q,a) by a move at mov_k "under either the cycle's rule or a detOf-determined rule".
    Reading 1 (cycle_value_too=False): the move is the one that delta gives for the context
    present.  Reading 2 (cycle_value_too=True): in addition, when mov_k != q, the mover may
    write the value that it writes on the cycle, whatever its context."""
    n = len(ms)
    L = len(cyc)
    V, proj, _ = D.lifted_graph_vertices_only(ms, cyc)
    index = {v: i for i, v in enumerate(V)}
    by_step = {}
    for v in V:
        by_step[(v[0], proj[v])] = v
    mov = D.movers_of(cyc)
    E = set()
    for v in V:
        k, q, a = v
        x = proj[v]
        p = mov[k]
        outs = set()
        b = delta.get((p, x[p - 1], x[p], x[(p + 1) % n]))
        if b is not None and b != x[p]:
            outs.add(b)
        if cycle_value_too and p != q:
            outs.add(cyc[(k + 1) % L][p])
        for b in outs:
            if b == x[p]:
                continue
            x2 = x[:p] + (b,) + x[p + 1:]
            w = by_step.get(((k + 1) % L, x2))
            if w is not None:
                E.add((index[v], index[w]))
    return len(E), D.find_directed_cycle(len(V), sorted(E)) is not None


for reading, flag in (('reading 1 (move given by the dictionary at the context present)', False),
                      ('reading 2 (in addition the mover may write its cycle value)', True)):
    n_cyc_old = 0
    for cr, yc in zip(recs, cyc_recs):
        cyc = [tuple(c) for c in yc['cycle']]
        delta = {tuple(e[:4]): e[4] for e in yc['table']} if 'table' in yc else D.det_of(cyc)[0]
        ne, has = old_rule_has_cycle(cr['ms'], cyc, delta, flag)
        n_cyc_old += has
    print('  %s: records whose graph has a directed cycle: %d of 97 (stored LP-feasible verdicts: %d)'
          % (reading, n_cyc_old, sum(r['lp_feasible'] for r in recs)))

json.dump(rows, open(os.path.join(HERE, 'check_corpus.json'), 'w'), indent=1)
with open(os.path.join(HERE, 'lp_certificates.json'), 'w') as f:
    json.dump({'note': 'One exact certificate per corpus record for the graph of detlib.lifted_graph: '
                       'a directed cycle (list of vertices (k, q, a), consecutive ones joined by an edge) '
                       'or a topological order y (y[target] > y[source] on every edge; vertices in the order of detlib.lifted_graph).',
               'records': certs}, f, separators=(',', ':'))
    f.write('\n')
print()
print('wrote check_corpus.json and lp_certificates.json (%d feasible, %d infeasible)' % (
    sum(1 for c in certs if c['verdict'] == 'feasible'), sum(1 for c in certs if c['verdict'] == 'infeasible')))
