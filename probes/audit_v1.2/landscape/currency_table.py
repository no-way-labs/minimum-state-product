#!/usr/bin/env python3
"""Cycle-level quantities of tab:currency-reframe, recomputed (v1.2 audit).

Inputs, all in the repository (read only):
  lean/LeanMn/LowerBound/SK/cycles_97_cache.json            97 cycles with their mover lists
  lean/LeanMn/LowerBound/SK/currencies_97.csv               per-record values stored in April 2026
  lean/LeanMn/LowerBound/SK/phase1_separation_summary.json  stored summary of probes/phase1_separation.py
  corpus_canonical.json                                     index of the 97-record corpus (no cycles)
  witnesses/witness_n9_p7776.json                           the valid system at n = 9, product 7776

Quantities, for a cycle C of L configurations on n sites with mover list mu:
  L            number of configurations of C
  T_mu         least period of the cyclic sequence mu (def:lengths of the paper)
  kappa_mover  number of distinct (site, left, own, right) at the L mover steps
  kappa_total  number of distinct (site, left, own, right) over all sites of all configurations
  H_pos_sum    sum over the sites of the entropy (bits) of the value of the site along C
  H_joint      entropy (bits) of (site, left, own, right) over the n*L pairs (configuration, site)

Separation measures, as probes/phase1_separation.py computes them, over n = 5..9
(n = 10 has one valid record and no candidate record):
  at each n the direction is the one with the larger gap,
      max(min(valid) - max(cand), min(cand) - max(valid));
  AUC_n     fraction of (valid, candidate) pairs at that n ordered in that direction, ties 1/2;
  AUC       mean of AUC_n over the five n;
  strict n  number of n with a positive gap, in either direction;
  CV        least over k in {0, 1, 2} of the population coefficient of variation, over n = 5..9,
            of mean(valid values at n) / n^k.
Added here: AUC(valid above), the mean over n of the fraction of pairs with the valid
record above the candidate record (ties 1/2), with one direction for all n.

Usage (standard library only):
  python3 probes/audit_v1.2/landscape/currency_table.py > probes/audit_v1.2/landscape/currency_table.out
"""
import collections
import csv
import hashlib
import json
import math
import os
import sys
from functools import reduce

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', '..'))
SK = os.path.join(R, 'lean', 'LeanMn', 'LowerBound', 'SK')
NS = [5, 6, 7, 8, 9]


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()[:16]


def ent(counter):
    tot = sum(counter.values())
    return -sum(v / tot * math.log2(v / tot) for v in counter.values() if v)


def min_period(seq):
    length = len(seq)
    for d in range(1, length + 1):
        if length % d == 0 and all(seq[i] == seq[(i + d) % length] for i in range(length)):
            return d
    return length


def fmt(x):
    return '%d' % x if isinstance(x, int) else '%.4f' % x


# ---------------------------------------------------------------- records
cache_path = os.path.join(SK, 'cycles_97_cache.json')
cache = json.load(open(cache_path))
recs = []
bad = 0
for r in cache:
    n, ms = r['n'], list(r['ms'])
    cyc = [tuple(c) for c in r['cycle']]
    mov = list(r['movers'])
    L = len(cyc)
    ok = (L == r['L'] == len(mov)) and len(set(cyc)) == L
    for k in range(L):
        a, b = cyc[k], cyc[(k + 1) % L]
        if [i for i in range(n) if a[i] != b[i]] != [mov[k]]:
            ok = False
        if any(not 0 <= a[i] < ms[i] for i in range(n)):
            ok = False
    bad += (not ok)
    ctx_mov = {(mov[k], cyc[k][(mov[k] - 1) % n], cyc[k][mov[k]], cyc[k][(mov[k] + 1) % n]) for k in range(L)}
    ctx_all = collections.Counter((p, c[(p - 1) % n], c[p], c[(p + 1) % n]) for c in cyc for p in range(n))
    prod = reduce(lambda x, y: x * y, ms, 1)
    recs.append(dict(
        cls=r['class'], valid=r['class'] in ('at_clb', 'at_smallN'), n=n, ms=tuple(ms), L=L,
        T_mu=min_period(mov), kappa_mover=len(ctx_mov), kappa_total=len(ctx_all),
        H_pos_sum=sum(ent(collections.Counter(c[p] for c in cyc)) for p in range(n)),
        H_joint=ent(ctx_all), prod=prod, log2_prod=math.log2(prod)))

print('currency_table.py')
print('input cycles_97_cache.json sha256[:16] =', sha(cache_path))
print('records: %d (valid %d, candidate %d); classes %s' % (
    len(recs), sum(r['valid'] for r in recs), sum(not r['valid'] for r in recs),
    dict(sorted(collections.Counter(r['cls'] for r in recs).items()))))
print('cycles that fail the check (closed, one mover per step as recorded, distinct configurations):', bad)

# stored per-record values
rows_csv = list(csv.DictReader(open(os.path.join(SK, 'currencies_97.csv'))))
maxdiff = collections.defaultdict(float)
for r, c in zip(recs, rows_csv):
    assert int(c['n']) == r['n'] and int(c['L']) == r['L']
    for k_csv, k in (('kappa_mov', 'kappa_mover'), ('kappa_tot', 'kappa_total'), ('H_pos_sum', 'H_pos_sum'),
                     ('H_joint', 'H_joint'), ('product', 'prod'), ('log2_product', 'log2_prod')):
        maxdiff[k] = max(maxdiff[k], abs(float(c[k_csv]) - r[k]))
print('largest |recomputed - currencies_97.csv| per column:', {k: float('%.1e' % v) for k, v in maxdiff.items()})

# cache against the corpus index
canon = json.load(open(os.path.join(R, 'corpus_canonical.json')))['records']
ck = collections.Counter((x['n'], tuple(x['ms']), x['L']) for x in canon)
rk = collections.Counter((x['n'], x['ms'], x['L']) for x in recs)
print('cache against corpus_canonical.json on (n, ordered state vector, L): %d of %d records agree' % (
    sum((ck & rk).values()), len(recs)))
for k in (ck - rk):
    print('   only in corpus_canonical.json:', k)
for k in (rk - ck):
    print('   only in cycles_97_cache.json :', k)

diff = [r for r in recs if r['T_mu'] != r['L']]
print('records with T_mu != L: %d of %d; by (class, n): %s; T_mu = L/2 on all of them: %s' % (
    len(diff), len(recs), dict(sorted(collections.Counter((r['cls'], r['n']) for r in diff).items())),
    all(2 * r['T_mu'] == r['L'] for r in diff)))

# ---------------------------------------------------------------- table
ROWS = [('log2 prod m', 'log2_prod', 'log2_product'), ('prod m', 'prod', 'product'),
        ('H_pos_sum', 'H_pos_sum', 'H_pos_sum'), ('H_joint', 'H_joint', 'H_joint'),
        ('L', 'L', 'L'), ('T_mu', 'T_mu', None),
        ('kappa_total', 'kappa_total', 'kappa_tot'), ('kappa_mover', 'kappa_mover', 'kappa_mov')]
stored = json.load(open(os.path.join(SK, 'phase1_separation_summary.json')))


def analyse(key):
    per = {}
    for n in NS:
        v = [r[key] for r in recs if r['n'] == n and r['valid']]
        s = [r[key] for r in recs if r['n'] == n and not r['valid']]
        above, below = min(v) - max(s), min(s) - max(v)
        d = '>' if above >= below else '<'
        gt = sum(1.0 if a > b else 0.5 if a == b else 0.0 for a in v for b in s) / (len(v) * len(s))
        per[n] = dict(d=d, margin=max(above, below), auc=gt if d == '>' else 1.0 - gt, gt=gt,
                      vmean=sum(v) / len(v), nv=len(v), ns=len(s))
    best = None
    for k in (0, 1, 2):
        vals = [per[n]['vmean'] / n ** k for n in NS]
        m = sum(vals) / len(vals)
        cv = (sum((x - m) ** 2 for x in vals) / len(vals)) ** 0.5 / abs(m)
        if best is None or cv < best[1]:
            best = (k, cv)
    return dict(per=per, auc=sum(per[n]['auc'] for n in NS) / len(NS),
                auc_gt=sum(per[n]['gt'] for n in NS) / len(NS),
                strict=[(n, per[n]['d']) for n in NS if per[n]['margin'] > 0], cv=best)


print()
print('records per n (valid, candidate):', {n: (sum(1 for r in recs if r['n'] == n and r['valid']),
                                             sum(1 for r in recs if r['n'] == n and not r['valid'])) for n in NS + [10]})
print()
print('Table over n = 5..9.  ">" = valid above candidate, "<" = valid below candidate.')
print('%-12s %-9s %-11s %-34s %-12s %s' % ('quantity', 'AUC', 'AUC(valid', 'strict n: [n and direction]', 'CV (k)',
                                         'stored summary: mean_auc, strict, CV'))
print(('%-12s %-9s %-11s' % ('', '(per-n dir)', ' above)')).rstrip())
res = {}
for label, key, skey in ROWS:
    a = analyse(key)
    res[key] = a
    st = stored.get(skey) if skey else None
    stxt = '%.4f, %d, %.4f' % (st['mean_auc'], st['n_strict_separation'], st['valid_saturation_cv']) if st else 'not in the stored summary'
    print('%-12s %-9.4f %-11.4f %-34s %-12s %s' % (
        label, a['auc'], a['auc_gt'], '%d: %s' % (len(a['strict']), ' '.join('%d%s' % x for x in a['strict'])),
        '%.4f (%d)' % (a['cv'][1], a['cv'][0]), stxt))
print()
print('Per-n direction and AUC_n (AUC_n in the direction shown):')
for label, key, _ in ROWS:
    print('%-12s %s' % (label, '  '.join('n=%d %s %.4f' % (n, res[key]['per'][n]['d'], res[key]['per'][n]['auc']) for n in NS)))

# ---------------------------------------------------------------- n = 9
print()
strip = [r for r in recs if r['n'] == 9 and r['valid']]
cand = [r for r in recs if r['n'] == 9 and not r['valid']]
assert len(strip) == 1 and len(cand) == 9
strip = strip[0]
print('n = 9: the valid record %s (class %s, product %d) and the nine candidate records (product %s)' % (
    strip['ms'], strip['cls'], strip['prod'], sorted({r['prod'] for r in cand})))
print('%-12s %-9s %-76s %s' % ('quantity', 'strip', 'nine candidates, sorted', 'candidates below / equal / above the strip'))
for label, key, _ in ROWS[2:]:
    vals = sorted(r[key] for r in cand)
    print('%-12s %-9s %-76s %d / %d / %d' % (
        label, fmt(strip[key]), ' '.join(fmt(v) for v in vals),
        sum(v < strip[key] for v in vals), sum(v == strip[key] for v in vals), sum(v > strip[key] for v in vals)))
print('candidate multisets at n = 9:', dict(collections.Counter(tuple(sorted(r['ms'])) for r in cand)))

# ---------------------------------------------------------------- valid records
print()
vals = [(r['cls'], r['n'], r['log2_prod'] / r['n']) for r in recs if r['valid']]
print('log2(prod m)/n on the 10 valid records: min %.4f, max %.4f, mean %.4f' % (
    min(v[2] for v in vals), max(v[2] for v in vals), sum(v[2] for v in vals) / len(vals)))
print('   ' + '  '.join('%s n=%d %.4f' % v for v in vals))
print('valid records, (class, n, L, T_mu):', [(r['cls'], r['n'], r['L'], r['T_mu']) for r in recs if r['valid']])

# ---------------------------------------------------------------- the valid system at n = 9, product 7776
print()
w = json.load(open(os.path.join(R, 'witnesses', 'witness_n9_p7776.json')))
ms = w['ms']
n = len(ms)
rules = w['rules']


def out(i, c):
    return rules[i]['%d,%d,%d' % (c[(i - 1) % n], c[i], c[(i + 1) % n])]


c = tuple(w['cycle_start'])
start = c
fires = [0] * n
movseq = []
one = True
while True:
    en = [i for i in range(n) if out(i, c) != c[i]]
    if len(en) != 1:
        one = False
        break
    i = en[0]
    fires[i] += 1
    movseq.append(i)
    d = list(c)
    d[i] = out(i, c)
    c = tuple(d)
    if c == start or len(movseq) > 10 ** 6:
        break
print('witnesses/witness_n9_p7776.json: ms %s, product %d' % (tuple(ms), reduce(lambda x, y: x * y, ms, 1)))
print('   walk from cycle_start: one privileged site at every step: %s; L = %d (stored cycle_length %d)' % (
    one, len(movseq), w['cycle_length']))
print('   firing counts per site %s, sum %d, gcd %d; least period of the mover sequence T_mu = %d' % (
    fires, sum(fires), reduce(math.gcd, fires), min_period(movseq)))
