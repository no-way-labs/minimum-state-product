"""Recount of the Axis C sweeps at n = 10 and n = 11 from the four stored result
files docs/axisc/axc_n1{0,1}_{,smt_}sweep_results.json.  Standard library only.
The files store verdicts and statistics; they store no cycle.

Usage: python3 sweep_check.py > sweep_check.out
"""
import json
import os
import statistics
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))


def J(p):
    return json.load(open(os.path.join(ROOT, p)))


def product(ms):
    x = 1
    for m in ms:
        x *= m
    return x


def sorted_multisets(n, bound):
    out = []

    def rec(prefix, p):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        m = prefix[-1] if prefix else 2
        rem = n - len(prefix) - 1
        while p * m * m ** rem < bound:
            rec(prefix + [m], p * m)
            m += 1
    rec([], 1)
    return out


for n in (10, 11):
    B = 4 * 3 ** (n - 2)
    mine = sorted_multisets(n, B)
    d = J('docs/axisc/axc_n%d_sweep_results.json' % n)
    s = J('docs/axisc/axc_n%d_smt_sweep_results.json' % n)
    res = d['results']
    sres = s['results']
    print('=' * 20, 'n = %d, B_n = %d' % (n, B))
    print('  sorted multisets with product < B_n (own enumeration):', len(mine),
          '| equal as a set to the list of the DFS file:', set(mine) == {tuple(r['sorted_ms']) for r in res})
    print('  DFS file: parameters', d['parameters'], '| runtime_s', d['runtime_s'], '= %.2f h' % (d['runtime_s'] / 3600))
    probes = [(r, o) for r in res for o in r['per_ordering'] if o.get('cycle_found')]
    with_c = [r for r in res if r['n_cycles_found'] > 0]
    without = [r for r in res if r['n_cycles_found'] == 0]
    print('  DFS: orderings tried per multiset', dict(Counter(r['n_orderings_tried'] for r in res)),
          '| ordering attempts', sum(len(r['per_ordering']) for r in res))
    print('  DFS: multisets with a cycle', len(with_c), '| without', len(without), '| probes (orderings with a cycle)', len(probes),
          '| Axis C fires on', sum(1 for _, o in probes if o['axc_sk_nonempty']))
    print('  DFS: keys stored per probe:', sorted(probes[0][1].keys()))
    print('  DFS: cycle lengths min %d max %d' % (min(o['L'] for _, o in probes), max(o['L'] for _, o in probes)))
    allbin = [o for r, o in probes if set(r['sorted_ms']) == {2}]
    print('  DFS: probe on the all-binary vector:', [(o['L'], o['n_det'], o['axc_n_ng'], o['axc_sk_size'], o['axc_scc']) for o in allbin])
    ab = (allbin[0]['axc_sk_size'], allbin[0]['axc_scc']['n_scc'], allbin[0]['axc_scc']['largest_scc_size'])
    same_dfs = [o for _, o in probes if (o['axc_sk_size'], o['axc_scc']['n_scc'], o['axc_scc']['largest_scc_size']) == ab and o['L'] == 2 * n]
    print('  DFS: probes with L = 2n and the sink-kernel statistics of the all-binary probe:', len(same_dfs),
          [o['ordering'] for o in same_dfs])
    print('  SMT file: parameters', s['parameters'], '| runtime_s', s['runtime_s'], '= %.2f h' % (s['runtime_s'] / 3600))
    print('  SMT: multisets', len(sres), '| equal as a set to the DFS multisets without a cycle:',
          {tuple(r['ms']) for r in sres} == {tuple(r['sorted_ms']) for r in without},
          '| state vector is the sorted multiset:', all(r['ms'] == sorted(r['ms']) for r in sres))
    print('  SMT: status', dict(Counter(r['status'] for r in sres)))
    found = [r for r in sres if r['status'] == 'found']
    print('  SMT: keys stored per record:', sorted(found[0].keys()), '| axc keys:', sorted(found[0]['axc'].keys()))
    print('  SMT: cycle lengths', dict(Counter(r['L'] for r in found)), '| dictionary sizes', dict(Counter(r['det_size'] for r in found)),
          '| first L tried', dict(Counter(r['per_L'][0]['L'] for r in sres)))
    print('  SMT: results for L below the cycle length:', dict(Counter(x['result'] for r in found for x in r['per_L'][:-1])))
    print('  SMT: (|SK|, number of SCCs, largest SCC):', dict(Counter(
        (r['axc']['sk_size'], r['axc']['scc']['n_scc'], r['axc']['scc']['largest_scc_size']) for r in found)),
        '| equal to the all-binary DFS probe on every record:',
        all((r['axc']['sk_size'], r['axc']['scc']['n_scc'], r['axc']['scc']['largest_scc_size']) == ab for r in found))
    print('  SMT: Axis C fires on', sum(1 for r in found if r['axc']['sk_nonempty']), 'of', len(found))
    print('  SMT: total time per multiset: max %.1f s; multisets above 90 s: %d; longest single solver call %.1f s'
          % (max(r['dt_total_s'] for r in sres), sum(1 for r in sres if r['dt_total_s'] > 90),
             max(x['elapsed_s'] for r in sres for x in r['per_L'])))
    for r in sres:
        if r['status'] != 'found':
            print('  SMT: not found:', r['ms'], 'product', r['product'], r['status'], 'total %.1f s' % r['dt_total_s'],
                  [(x['L'], x['result'], x['elapsed_s']) for x in r['per_L']])
    fr = [o['axc_sk_size'] / o['axc_n_ng'] for _, o in probes] + [r['axc']['sk_size'] / r['axc']['n_ng'] for r in found]
    fr_d = [o['axc_sk_size'] / o['axc_n_ng'] for _, o in probes]
    fr_s = [r['axc']['sk_size'] / r['axc']['n_ng'] for r in found]
    Ls = [o['L'] for _, o in probes] + [r['L'] for r in found]
    print('  both tools: probes', len(fr), '= %d + %d' % (len(probes), len(found)), '| multisets with a probe', len(with_c) + len(found), 'of', len(res),
          '| Axis C fires on all:', all(o['axc_sk_nonempty'] for _, o in probes) and all(r['axc']['sk_nonempty'] for r in found))
    print('  both tools: |SK|/|NG| min %.4f max %.4f mean %.4f | DFS probes mean %.4f | SMT probes mean %.4f | L min %d max %d'
          % (min(fr), max(fr), statistics.mean(fr), statistics.mean(fr_d), statistics.mean(fr_s), min(Ls), max(Ls)))
    print('  probes that are the two-state cycle of length 2n by their statistics: %d SMT + %d DFS = %d of %d'
          % (len(found), len(same_dfs), len(found) + len(same_dfs), len(fr)))
    tgt = sorted([2, 2, 2, 4] + [3] * (n - 4))
    for r in res:
        if r['sorted_ms'] == tgt:
            print('  multiset', tgt, 'product', r['product'], '= 32*3^(n-4):', r['product'] == 32 * 3 ** (n - 4), '| DFS:',
                  [(o['ordering'], 'cycle L=%d, fires %s' % (o['L'], o['axc_sk_nonempty']) if o.get('cycle_found') else 'no cycle') for o in r['per_ordering']])
    for r in sres:
        if r['ms'] == tgt:
            print('  multiset', tgt, '| SMT:', r['status'], 'L', r.get('L'), r.get('axc'))
