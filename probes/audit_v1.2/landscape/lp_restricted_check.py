#!/usr/bin/env python3
"""Circulation LP with and without c_self edges on the 97 cached cycles (v1.2 audit).

The script rebuilds the lifted-defect graph of each cycle of
lean/LeanMn/LowerBound/SK/cycles_97_cache.json and solves two linear programs:
the circulation LP on all edges, and the LP on the edges that are not of type
c_self (transport, c_left, c_right and the remaining edges).  A record is
"feasible" when the LP  max sum(f)  subject to  conservation at every vertex,
0 <= f <= 1,  has a positive optimum (tolerance 1e-9, floating point, HiGHS).

The graph construction follows docs/axisc/probe_strengthening1_n8_subthreshold.py
(build_lifted_graph, solve_circulation_lp).  Two stored results serve as checks:
  corpus_canonical.json, field lp_feasible              (LP on all edges)
  docs/lean_docs/topo_revival/wave6/phaseW6_t2_results.json   (both LPs, 19 records)

The subclass of app:lndsc-topo is "longest cyclic run of entries m_i = 3 at most 1".

Usage (needs numpy and scipy):
  python3 probes/audit_v1.2/landscape/lp_restricted_check.py > probes/audit_v1.2/landscape/lp_restricted_check.out
"""
import collections
import json
import os
import sys

import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', '..'))
cache = json.load(open(os.path.join(R, 'lean', 'LeanMn', 'LowerBound', 'SK', 'cycles_97_cache.json')))
canon = json.load(open(os.path.join(R, 'corpus_canonical.json')))['records']
canon_lp = collections.defaultdict(list)
for x in canon:
    canon_lp[(x['n'], tuple(x['ms']), x['L'])].append(x['lp_feasible'])
t2 = json.load(open(os.path.join(R, 'docs', 'lean_docs', 'topo_revival', 'wave6', 'phaseW6_t2_results.json')))


def ltr(ms):
    """Longest cyclic run of entries equal to 3."""
    n = len(ms)
    t = [m == 3 for m in ms]
    if not any(t):
        return 0
    if all(t):
        return n
    best = cur = 0
    for v in t + t:
        cur = cur + 1 if v else 0
        best = max(best, cur)
    return min(best, n)


def lifted(rec):
    ms = rec['ms']
    n = len(ms)
    cycle = [tuple(c) for c in rec['cycle']]
    movers = rec['movers']
    L = len(cycle)
    det = {}
    for k, v in rec['det'].items():
        det[tuple(int(z) for z in k.strip('()').split(','))] = v
    cyc = set(cycle)
    vt = [sorted({c[q] for c in cycle}) for q in range(n)]
    move = {k: v for k, v in det.items() if v != k[2]}
    V = []
    idx = {}
    cfg = {}
    for k in range(L):
        for q in range(n):
            for a in vt[q]:
                if a == cycle[k][q]:
                    continue
                nc = list(cycle[k])
                nc[q] = a
                nc = tuple(nc)
                if nc in cyc:
                    continue
                idx[(k, q, a)] = len(V)
                V.append((k, q, a))
                cfg[(k, q, a)] = nc
    E = []
    for (k, q, a) in V:
        c = cfg[(k, q, a)]
        mk = movers[k]
        adj = {(q - 1) % n, q, (q + 1) % n}
        for p in range(n):
            vn = move.get((p, c[(p - 1) % n], c[p], c[(p + 1) % n]))
            if vn is None or vn == c[p]:
                continue
            cs = list(c)
            cs[p] = vn
            cs = tuple(cs)
            if p == mk and p not in adj:
                et = 'transport'
            elif p == q:
                et = 'c_self'
            elif p == (q - 1) % n:
                et = 'c_left'
            elif p == (q + 1) % n:
                et = 'c_right'
            else:
                et = 'other'
            tgt = None
            if et == 'transport':
                cand = ((k + 1) % L, q, a)
                if cand in idx:
                    tgt = cand
            if tgt is None:
                if cs in cyc:
                    continue
                for kk in range(L):
                    ck = cycle[kk]
                    diff = [(i, cs[i]) for i in range(n) if cs[i] != ck[i]]
                    if len(diff) == 1:
                        cand = (kk, diff[0][0], diff[0][1])
                        if cand in idx:
                            tgt = cand
                            break
                if tgt is None:
                    continue
            E.append((idx[(k, q, a)], idx[tgt], et))
    return V, E


def feasible(nv, E):
    if not E:
        return False
    rows = []
    cols = []
    data = []
    for j, (s, t, _) in enumerate(E):
        rows += [s, t]
        cols += [j, j]
        data += [-1.0, 1.0]
    A = coo_matrix((data, (rows, cols)), shape=(nv, len(E))).tocsr()
    res = linprog(-np.ones(len(E)), A_eq=A, b_eq=np.zeros(nv), bounds=[(0.0, 1.0)] * len(E), method='highs')
    return bool(res.success and res.fun < -1e-9)


rows_out = []
mismatch = []
for r in cache:
    V, E = lifted(r)
    full = feasible(len(V), E)
    rest = feasible(len(V), [e for e in E if e[2] != 'c_self'])
    key = (r['n'], tuple(r['ms']), r['L'])
    cl = canon_lp.get(key)
    if cl is not None and full not in cl:
        mismatch.append((key, full, cl))
    rows_out.append(dict(cls=r['class'], cand=r['class'] in ('sub', 'sub_n9table7'), n=r['n'], ms=tuple(r['ms']),
                         L=r['L'], nV=len(V), nE=len(E), types=dict(collections.Counter(e[2] for e in E)),
                         full=full, rest=rest, insub=ltr(r['ms']) <= 1, key=key))

print('lp_restricted_check.py   numpy %s, scipy %s, python %s' % (np.__version__, scipy.__version__, sys.version.split()[0]))
print('records: %d (candidate %d, valid %d)' % (len(rows_out), sum(x['cand'] for x in rows_out), sum(not x['cand'] for x in rows_out)))
matched = [x for x in rows_out if x['key'] in canon_lp]
print('check 1, LP on all edges against corpus_canonical.json lp_feasible: %d records matched on (n, ordered vector, L); disagreements: %s' % (
    len(matched), mismatch))
print('   records of the cache with no match in corpus_canonical.json:', [x['key'] for x in rows_out if x['key'] not in canon_lp])
by = {x['key']: x for x in rows_out}
n_cmp = n_ok = 0
for row in t2['rows']:
    x = by.get((row['n'], tuple(row['ms']), row['L']))
    if x is None:
        continue
    n_cmp += 1
    n_ok += (x['nV'] == row['n_vert'] and x['nE'] == row['n_edge'] and x['full'] == row['feas_all'] and x['rest'] == row['feas_no_cself'])
print('check 2, against phaseW6_t2_results.json (stored rows %d): %d rows matched on (n, ordered vector, L); equal on (vertices, edges, both verdicts): %d' % (
    len(t2['rows']), n_cmp, n_ok))

tot = collections.Counter()
for x in rows_out:
    tot.update(x['types'])
print('edges by type, summed over the 97 records:', dict(sorted(tot.items())))

print()
print('Verdicts by class.  full = LP on all edges; restricted = LP without c_self edges.')
tab = collections.Counter()
for x in rows_out:
    tab[('candidate' if x['cand'] else 'valid', 'full feasible' if x['full'] else 'full infeasible',
         'restricted feasible' if x['rest'] else 'restricted infeasible')] += 1
for k in sorted(tab):
    print('   %-10s %-16s %-22s %d' % (k + (tab[k],)))
cand = [x for x in rows_out if x['cand']]
print()
print('Candidate records by n and subclass (longest ternary run <= 1):')
for label, sel in (('n = 8', lambda x: x['n'] == 8), ('n = 9', lambda x: x['n'] == 9), ('n = 8 and 9', lambda x: x['n'] in (8, 9)),
                   ('n = 5, 6, 7', lambda x: x['n'] in (5, 6, 7)), ('all n', lambda x: True)):
    s = [x for x in cand if sel(x)]
    ins = [x for x in s if x['insub']]
    outs = [x for x in s if not x['insub']]
    print('   %-12s records %2d; in subclass %2d, restricted feasible on %2d; outside subclass %2d, restricted feasible on %2d; full feasible on %2d' % (
        label, len(s), len(ins), sum(x['rest'] for x in ins), len(outs), sum(x['rest'] for x in outs), sum(x['full'] for x in s)))
print()
print('Candidate records at n = 9:')
for x in cand:
    if x['n'] == 9:
        print('   ms=%s L=%d vertices=%d edges=%d c_self edges=%d full=%s restricted=%s longest ternary run=%d' % (
            x['ms'], x['L'], x['nV'], x['nE'], x['types'].get('c_self', 0), x['full'], x['rest'], ltr(x['ms'])))
val = [x for x in rows_out if not x['cand']]
print()
print('Valid records: full feasible on %d of %d; restricted feasible on %d of %d' % (
    sum(x['full'] for x in val), len(val), sum(x['rest'] for x in val), len(val)))
agree = sum(1 for x in rows_out if x['full'] == x['rest'])
print('Records on which the two LPs give the same verdict: %d of %d; records on which they differ: %s' % (
    agree, len(rows_out), [(x['cls'], x['n'], x['ms'], 'full=%s' % x['full'], 'restricted=%s' % x['rest']) for x in rows_out if x['full'] != x['rest']]))
