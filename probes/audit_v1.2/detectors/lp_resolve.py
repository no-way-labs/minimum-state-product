"""Re-solves the circulation LP of C1 with the functions of the repository
(build_lifted_graph and solve_circulation_lp of the wave-4 driver; scipy HiGHS,
floating point) on the 97 corpus cycles, and compares:

  1. the graph of the repository code with the graph of detlib.lifted_graph
     (the definition printed in the companion note), vertex list and edge list;
  2. the LP verdict with the stored verdict and with the directed-cycle test;
  3. the edge types in the support of the returned optimum with the values
     stored in phaseW4_results.json (the 29 records of tab:corpus-full);
  4. the LP with the c_self edges deleted;
  5. the reversed cycle on the 19 core records.

Usage: python3.13 -B lp_resolve.py > lp_resolve.out
(numpy 2.4.0 and scipy 1.17.0, the pins of requirements.txt)
"""
import importlib.util
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402

sys.path.insert(0, os.path.join(ROOT, 'docs'))
import verifier  # noqa: F401,E402  (pins the copies under docs/ before the driver edits sys.path)
import verify_witnesses  # noqa: F401,E402
spec = importlib.util.spec_from_file_location(
    'wave4', os.path.join(ROOT, 'probes', 'topo_revival', 'wave4', 'probe_wave4_combined_2026-05-03.py'))
wave4 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wave4)
import numpy  # noqa: E402
import scipy  # noqa: E402

print('python', sys.version.split()[0], '| numpy', numpy.__version__, '| scipy', scipy.__version__)

canon = json.load(open(os.path.join(ROOT, 'corpus_canonical.json')))['records']
cyc_recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
w4 = json.load(open(os.path.join(ROOT, 'docs/lean_docs/topo_revival/wave4/phaseW4_results.json')))
w4k = {(r['n'], tuple(r['ms'])): r for r in w4['corpus_all_results']}
ids29 = [r['id'] for r in json.load(open(os.path.join(ROOT, 'corpus.json')))['records']]


def support_hist(E, lp):
    return dict(Counter(E[i][2].split('[')[0] for i in lp.get('support', [])))


print()
print('=' * 20, '1-4. all 97 records')
agg = Counter()
rows = []
for cr, yc in zip(canon, cyc_recs):
    ms = cr['ms']
    cyc = [tuple(c) for c in yc['cycle']]
    det_cycle, _ = D.det_of(cyc)
    is_valid = cr['class'] in ('at_smallN', 'at_clb')
    delta = {tuple(e[:4]): e[4] for e in yc['table']} if is_valid else det_cycle
    rec = {'ms': ms, 'n': cr['n'], 'cycle': [list(c) for c in cyc], 'movers': D.movers_of(cyc), 'det': delta, 'L': cr['L']}
    V, E, other = wave4.build_lifted_graph(rec, log_other=True)
    V2, proj, E2 = D.lifted_graph(ms, cyc, delta)
    same_graph = ([tuple(v) for v in V] == V2) and ([(s, t, ty) for s, t, ty in E] == [(i, j, ty) for i, j, ty, p in E2])
    lp = wave4.solve_circulation_lp(len(V), E)
    dic = D.find_directed_cycle(len(V2), E2) is not None
    phi = lp.get('phi', [])
    frac = sum(1 for x in phi if 1e-9 < x < 1 - 1e-9)
    E_ns = [e for e in E if not e[2].startswith('c_self')]
    lp_ns = wave4.solve_circulation_lp(len(V), E_ns)
    row = {'id': cr['id'], 'class': cr['class'], 'n': cr['n'], 'ms': ms, 'feasible': lp['feasible'],
           'objective': lp.get('objective'), 'supp_size': lp['supp_size'], 'supp_hist': support_hist(E, lp),
           'n_fractional': frac, 'feasible_no_c_self': lp_ns['feasible'], 'supp_size_no_c_self': lp_ns['supp_size'],
           'supp_hist_no_c_self': support_hist(E_ns, lp_ns), 'other_edges': sum(other.values())}
    rows.append(row)
    agg['repository graph == graph of the printed definition (vertex list and edge list)'] += same_graph
    agg['LP verdict == stored lp_feasible'] += (lp['feasible'] == cr['lp_feasible'])
    agg['LP verdict == directed-cycle test'] += (lp['feasible'] == dic)
    agg['support size == stored lp_supp_size'] += (lp['supp_size'] == cr['lp_supp_size'])
    agg['edges of type other'] += sum(other.values())
for k, v in agg.items():
    print('  %-80s %d' % (k, v))
feas = [r for r in rows if r['feasible']]
print('  feasible', len(feas), '| infeasible', len(rows) - len(feas))
print('  records with a flow value strictly between 0 and 1 in the returned optimum:', sum(1 for r in rows if r['n_fractional']))
print('  objective == -(support size) on every feasible record:', all(abs(r['objective'] + r['supp_size']) < 1e-6 for r in feas))
print('  infeasible records: objective', sorted({r['objective'] for r in rows if not r['feasible']}), '| support sizes', sorted({r['supp_size'] for r in rows if not r['feasible']}))
print('  LP without c_self edges: feasible on %d of the %d feasible records; feasible on %d of the %d infeasible records'
      % (sum(r['feasible_no_c_self'] for r in feas), len(feas),
         sum(r['feasible_no_c_self'] for r in rows if not r['feasible']), len(rows) - len(feas)))
print('  feasible records with the same support size without c_self edges: %d of %d; exceptions: %s'
      % (sum(r['supp_size'] == r['supp_size_no_c_self'] for r in feas), len(feas),
         [(r['id'], tuple(r['ms']), r['supp_size'], r['supp_size_no_c_self']) for r in feas if r['supp_size'] != r['supp_size_no_c_self']]))
print('  feasible records with c_self in the support of the returned optimum: %d of %d' % (sum(1 for r in feas if r['supp_hist'].get('c_self')), len(feas)))
print('  n = 9 candidate records (support size with all edges / without c_self edges):')
for r in rows:
    if r['class'] == 'sub_n9table7':
        print('     id %d %s: %s, objective %s, support %d | without c_self: %s, support %d'
              % (r['id'], tuple(r['ms']), 'feasible' if r['feasible'] else 'infeasible', r['objective'], r['supp_size'],
                 'feasible' if r['feasible_no_c_self'] else 'infeasible', r['supp_size_no_c_self']))

print()
print('=' * 20, '3. the 29 records of tab:corpus-full: support of the optimum, this run against phaseW4_results.json')
diff = 0
for i in ids29:
    r = rows[i - 1]
    w = w4k[(r['n'], tuple(r['ms']))]
    if w['supp_edge_type_hist'] != r['supp_hist']:
        diff += 1
        print('     differs: id %d %s  stored %s  this run %s' % (i, tuple(r['ms']), w['supp_edge_type_hist'], r['supp_hist']))
print('  records with a different support histogram: %d of 29' % diff)
core = [rows[i - 1] for i in ids29 if rows[i - 1]['class'] == 'sub']
for name, key in (('this run, all edges', 'supp_hist'), ('this run, c_self edges deleted', 'supp_hist_no_c_self')):
    pooled = Counter()
    for r in core:
        pooled.update(r[key])
    tot = sum(pooled.values())
    print('  19 core records, %s: pooled support %s of %d = %s' % (
        name, dict(pooled), tot, {k: '%.2f%%' % (100.0 * v / tot) for k, v in sorted(pooled.items())}))
print('  19 core records with c_self in the support, this run:', [(tuple(r['ms']), r['supp_hist']) for r in core if r['supp_hist'].get('c_self')])

print()
print('=' * 20, '5. reversal of the cycle, 19 core records')
n_ok = 0
n_swap = 0
n_supp_swap = 0
for i in ids29:
    r = rows[i - 1]
    if r['class'] != 'sub':
        continue
    ms = r['ms']
    fwd = [tuple(c) for c in cyc_recs[i - 1]['cycle']]
    rev = [fwd[0]] + fwd[:0:-1]
    ok, rep = D.is_candidate_cycle(ms, rev)
    df, _ = D.det_of(fwd)
    Vf, _, Ef = D.lifted_graph(ms, fwd, df)
    hf = dict(Counter(e[2] for e in Ef))
    line = '  id %2d %s L=%d forward edge types %s' % (i, tuple(ms), len(fwd), dict(sorted(hf.items())))
    if not ok:
        line += ' | reversed sequence is not a candidate cycle (%d conflicting dictionary entries)' % rep['dictionary_conflicts']
    else:
        n_ok += 1
        dr, _ = D.det_of(rev)
        Vr, _, Er = D.lifted_graph(ms, rev, dr)
        hr = dict(Counter(e[2] for e in Er))
        swap = (hr.get('c_left', 0) == hf.get('c_right', 0) and hr.get('c_right', 0) == hf.get('c_left', 0)
                and hr.get('transport', 0) == hf.get('transport', 0) and hr.get('c_self', 0) == hf.get('c_self', 0))
        n_swap += swap
        rec = {'ms': ms, 'n': len(ms), 'cycle': [list(c) for c in rev], 'movers': D.movers_of(rev), 'det': dr, 'L': len(rev)}
        V, E, _ = wave4.build_lifted_graph(rec, log_other=False)
        lp = wave4.solve_circulation_lp(len(V), E)
        sr = support_hist(E, lp)
        sf = r['supp_hist']
        supp_swap = (sr.get('c_left', 0) == sf.get('c_right', 0) and sr.get('c_right', 0) == sf.get('c_left', 0)
                     and sr.get('transport', 0) == sf.get('transport', 0) and sr.get('c_self', 0) == sf.get('c_self', 0))
        n_supp_swap += supp_swap
        line += ' | reversed: edge types %s, counts of c_left and c_right exchanged: %s | LP %s; support forward %s, reversed %s, exchanged: %s' % (
            dict(sorted(hr.items())), swap, 'feasible' if lp['feasible'] else 'infeasible', dict(sorted(sf.items())), dict(sorted(sr.items())), supp_swap)
    print(line)
print('  reversed sequence is a candidate cycle on %d of 19; edge-type counts exchanged on %d of these; support counts exchanged on %d of these'
      % (n_ok, n_swap, n_supp_swap))

print()
print('=' * 20, '6. the three variants of the construction in the wave-3 driver (v2a, v2b, v2c), 11 records')
spec3 = importlib.util.spec_from_file_location(
    'wave3', os.path.join(ROOT, 'probes', 'topo_revival', 'wave3', 'probe_wave3_combined_2026-04-26.py'))
wave3 = importlib.util.module_from_spec(spec3)
spec3.loader.exec_module(wave3)
w3 = json.load(open(os.path.join(ROOT, 'docs/lean_docs/topo_revival/wave3/phaseW3_results.json')))
pert_keys = sorted({(p['class'], tuple(p['ms'])) for p in w3['perturbation']})
by_ms = {tuple(r['ms']): r for r in rows}
flips = 0
runs = 0
for variant in ('v2a', 'v2b', 'v2c'):
    out = []
    for cls, ms in pert_keys:
        r = by_ms[ms]
        yc = cyc_recs[r['id'] - 1]
        cyc = [tuple(c) for c in yc['cycle']]
        det_cycle, _ = D.det_of(cyc)
        delta = {tuple(e[:4]): e[4] for e in yc['table']} if 'table' in yc else det_cycle
        rec = {'class': cls, 'ms': list(ms), 'n': len(ms), 'cycle': [list(c) for c in cyc], 'movers': D.movers_of(cyc), 'det': delta, 'L': len(cyc)}
        V, E, _, nvert = wave3.build_lifted_graph(rec, variant)
        lp = wave3.solve_circulation_lp(nvert, E)
        runs += 1
        flips += (lp['feasible'] != r['feasible'])
        out.append((ms, 'feasible' if lp['feasible'] else 'infeasible', len(E)))
    print('  %s: %s' % (variant, out))
print('  runs %d; verdicts that differ from the unperturbed graph: %d' % (runs, flips))

print()
print('=' * 20, '7. the ten valid-system records rebuilt with the builders of the wave-4 driver')
ab = wave4.load_smalln_witnesses()
clb = wave4.build_at_corpus()
by_key = {(r['class'], r['n']): r for r in cyc_recs if 'table' in r}
for built, cls in ((ab, 'at_smallN'), (clb, 'at_clb')):
    for b in built:
        y = by_key[(cls, b['n'])]
        tab = {tuple(e[:4]): e[4] for e in y['table']}
        same_cycle = [list(c) for c in b['cycle']] == [list(c) for c in y['cycle']]
        same_table = {tuple(int(x) for x in k): int(v) for k, v in b['det'].items()} == tab
        print('  %s n=%d %s: verify_system valid (builder), good cycle equal to the corpus cycle: %s, rule table equal: %s (%d entries)'
              % ('absorber (docs/verify_witnesses.py)' if cls == 'at_smallN' else 'ternary strip (build_clb_witness_v2)',
                 b['n'], tuple(b['ms']), same_cycle, same_table, len(tab)))
json.dump(rows, open(os.path.join(HERE, 'lp_resolve.json'), 'w'), indent=1)
