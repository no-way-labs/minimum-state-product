"""Regenerates a sample of the probes of the Axis C sweeps at n = 10 and n = 11
(the stored result files hold no cycle) with the enumerators of the repository,
and recomputes every stored number of each regenerated probe with detlib (the
definitions printed in the companion note).

Sample
------
* DFS probes: among the probes whose stored enumeration time is at most 3 s,
  every k-th in file order (13 per n), and every probe on the multiset
  {2^3, 3^(n-4), 4}.  Enumerator:
  probe_strengthening1_n8_subthreshold.enumerate_cycles(ordering, n, 6n, 90 s, 1).
* SMT probes: the five (n = 10) or four (n = 11) with the shortest stored solver
  time and the median one.  Solver: probe_cycle_smt.build_cycle_smt(ms, L = 2n).
* The all-binary cycle of length 2n placed on three larger state vectors.

Usage: python3.13 -B sweep_sample_regen.py > sweep_sample_regen.out
(z3-solver 4.16.0; about 5 minutes)
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402

sys.path.insert(0, os.path.join(ROOT, 'docs'))
import verifier  # noqa: F401,E402
import verify_witnesses  # noqa: F401,E402
sys.path.insert(0, os.path.join(ROOT, 'docs', 'axisc'))
import probe_strengthening1_n8_subthreshold as psub  # noqa: E402
from probe_cycle_smt import build_cycle_smt  # noqa: E402
import z3  # noqa: E402

print('python', sys.version.split()[0], '| z3', z3.get_version_string())
T0 = time.time()


def own(ms, cyc):
    ok, _ = D.is_candidate_cycle(ms, cyc)
    det, _ = D.det_of(cyc)
    a = D.axis_c(ms, cyc, det)
    return ok, det, a


tot = {'dfs': 0, 'dfs_ok': 0, 'smt': 0, 'smt_ok': 0}
for n in (10, 11):
    d = json.load(open(os.path.join(ROOT, 'docs/axisc/axc_n%d_sweep_results.json' % n)))
    probes = [(r, o) for r in d['results'] for o in r['per_ordering'] if o.get('cycle_found')]
    quick = [(r, o) for r, o in probes if o['dt_enum_s'] <= 3.0]
    step = max(1, len(quick) // 13)
    sample = quick[::step][:13]
    tgt = sorted([2, 2, 2, 4] + [3] * (n - 4))
    for r, o in probes:
        if r['sorted_ms'] == tgt and all(o is not o2 for _, o2 in sample):
            sample.append((r, o))
    print()
    print('=' * 20, 'n = %d: DFS probes %d, with stored enumeration time <= 3 s: %d, sample %d' % (n, len(probes), len(quick), len(sample)), flush=True)
    for r, o in sample:
        ms = o['ordering']
        t = time.time()
        g = psub.enumerate_cycles(list(ms), n, 6 * n, 90.0, 1)
        dt = time.time() - t
        tot['dfs'] += 1
        if not g:
            print('   %s: no cycle within 90 s' % ms, flush=True)
            continue
        cyc = [tuple(c) for c in g[0][0]]
        ok, det, a = own(ms, cyc)
        st = o['axc_scc']
        match = ((len(cyc), len(det), a['n_ng'], a['n_edges'], a['misses'], a['sk_size'], a['fires'], round(a['sk_size'] / a['n_ng'], 4),
                  a['n_scc'], a['n_nontrivial_scc'], a['largest_scc']) ==
                 (o['L'], o['n_det'], o['axc_n_ng'], o['axc_n_edges'], o['axc_det_partial_misses'], o['axc_sk_size'], o['axc_sk_nonempty'],
                  o['axc_sk_frac'], st['n_scc'], st['n_nontrivial_scc'], st['largest_scc_size']))
        tot['dfs_ok'] += (ok and match)
        used = [len({c[i] for c in cyc}) for i in range(n)]
        print('   %s: L %d | candidate cycle %s | |SK| %d of |NG| %d, fires %s | every stored number reproduced: %s | states used per site %s | %.1f s'
              % (ms, len(cyc), ok, a['sk_size'], a['n_ng'], a['fires'], match, used, dt), flush=True)

    s = json.load(open(os.path.join(ROOT, 'docs/axisc/axc_n%d_smt_sweep_results.json' % n)))
    found = sorted([r for r in s['results'] if r['status'] == 'found'], key=lambda r: (r['per_L'][-1]['elapsed_s'], r['ms']))
    k = 5 if n == 10 else 4
    sample = found[:k] + [found[len(found) // 2]]
    print('=' * 20, 'n = %d: SMT probes %d, sample %d' % (n, len(found), len(sample)), flush=True)
    for r in sample:
        ms = r['ms']
        t = time.time()
        out = build_cycle_smt(tuple(ms), r['L'], break_sym=True, timeout_s=90.0, verbose=False)
        dt = time.time() - t
        tot['smt'] += 1
        if out['result'] != 'sat':
            print('   %s: solver result %s in %.1f s' % (ms, out['result'], dt), flush=True)
            continue
        cyc = [tuple(c) for c in out['cycle']]
        ok, det, a = own(ms, cyc)
        st = r['axc']
        match = ((len(cyc), len(det), a['n_ng'], a['n_edges'], a['sk_size'], a['fires'], round(a['sk_size'] / a['n_ng'], 4),
                  a['n_scc'], a['n_nontrivial_scc'], a['largest_scc']) ==
                 (r['cycle_L'], r['det_size'], st['n_ng'], st['n_edges'], st['sk_size'], st['sk_nonempty'], st['sk_frac'],
                  st['scc']['n_scc'], st['scc']['n_nontrivial_scc'], st['scc']['largest_scc_size']))
        tot['smt_ok'] += (ok and match)
        states = sorted({c[i] for c in cyc for i in range(n)})
        print('   %s: L %d | candidate cycle %s | |SK| %d of |NG| %d, fires %s | every stored number reproduced: %s | states that occur on the cycle %s | %.1f s'
              % (ms, len(cyc), ok, a['sk_size'], a['n_ng'], a['fires'], match, states, dt), flush=True)

print()
print('=' * 20, 'the all-binary cycle of length 2n on other state vectors')
for n, vectors in ((9, ([2] * 9, [2, 2, 2, 2, 2, 3, 3, 3, 9], [2, 2, 3, 2, 9, 2, 2, 3, 3])),
                   (10, ([2] * 10, sorted([2, 2, 2, 4] + [3] * 6), [2, 2, 3, 4, 3, 3, 3, 3, 3, 2])),
                   (11, ([2] * 11, [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 6], sorted([2, 2, 2, 4] + [3] * 7)))):
    g = psub.enumerate_cycles([2] * n, n, 6 * n, 30.0, 1)
    cyc = [tuple(c) for c in g[0][0]]
    for ms in vectors:
        ok, det, a = own(ms, cyc)
        print('   n = %d, state vector %s: the all-binary cycle (L = %d) is a candidate cycle: %s | dictionary entries %d | |SK| %d of |NG| %d, SCCs %d, largest %d'
              % (n, ms, len(cyc), ok, len(det), a['sk_size'], a['n_ng'], a['n_scc'], a['largest_scc']), flush=True)
print()
print('DFS probes regenerated: %d; candidate cycle with every stored number reproduced: %d' % (tot['dfs'], tot['dfs_ok']))
print('SMT probes regenerated: %d; candidate cycle with every stored number reproduced: %d' % (tot['smt'], tot['smt_ok']))
print('total %.0f s' % (time.time() - T0))
