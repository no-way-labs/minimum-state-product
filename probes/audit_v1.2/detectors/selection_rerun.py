"""Reruns, with the enumerator of the repository (wave-4 driver), the three
selections of candidate cycles at n in {5, 6, 7} that the companion note reports, and
tests every cycle found with detlib (the definitions printed in the companion note):

  A. the 19 core records of the corpus: a stride sample of 8 ordered state
     vectors per n from the lexicographic list of all ordered state vectors with
     product below B_n, first cycle found within 2 s of wall-clock time
     (build_sub_corpus of the wave-4 driver);
  B. the records at the largest products below B_n (sharpness_test of the
     wave-5 driver: the 3 ordered vectors of largest product, 2 s each);
  C. the random sample (random_multiset_test of the wave-5 driver: 5 ordered
     vectors per n after random.Random(42).shuffle, 1.5 s each).

The enumerator is a depth-first search in a fixed order; a time budget decides
only whether its first cycle is reached.

Usage: python3.13 -B selection_rerun.py > selection_rerun.out
"""
import importlib.util
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402

sys.path.insert(0, os.path.join(ROOT, 'docs'))
import verifier  # noqa: F401,E402
import verify_witnesses  # noqa: F401,E402
spec = importlib.util.spec_from_file_location(
    'wave4', os.path.join(ROOT, 'probes', 'topo_revival', 'wave4', 'probe_wave4_combined_2026-05-03.py'))
wave4 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wave4)

L_MAX = {5: 40, 6: 24, 7: 18}
cyc_recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
stored = {(r['n'], tuple(r['ms'])): [tuple(c) for c in r['cycle']] for r in cyc_recs}
w5 = json.load(open(os.path.join(ROOT, 'docs/lean_docs/topo_revival/wave5/phaseW5_results.json')))


def test(ms, cyc):
    ok, _ = D.is_candidate_cycle(ms, cyc)
    det, _ = D.det_of(cyc)
    V, proj, E = D.lifted_graph(ms, cyc, det)
    feas = D.find_directed_cycle(len(V), E) is not None
    ax = D.axis_c(ms, cyc, det, with_scc=False)
    return ok, feas, ax['fires']


print('=' * 20, 'A. stride sample (the 19 core records)')
n_found = 0
n_same = 0
for n in (5, 6, 7):
    lst = wave4.enumerate_multisets(n, wave4.m_n(n))
    stride = max(1, len(lst) // 9)
    pick = lst[::stride][:8]
    print('  n = %d: %d ordered state vectors with product < %d, stride %d' % (n, len(lst), wave4.m_n(n), stride))
    for ms in pick:
        t = time.time()
        got = wave4.enumerate_cycles(ms, n, L_MAX[n], 2.0, 1)
        dt = time.time() - t
        if not got:
            print('     %s: no cycle within 2 s (%.2f s) | corpus record: %s' % (ms, dt, (n, ms) in stored))
            continue
        cyc = [tuple(c) for c in got[0][0]]
        ok, feas, fires = test(ms, cyc)
        same = stored.get((n, ms)) == cyc
        n_found += 1
        n_same += same
        print('     %s: cycle of length %d in %.2f s | candidate cycle %s | LP %s | Axis C %s | identical to the corpus cycle: %s'
              % (ms, len(cyc), dt, ok, 'feasible' if feas else 'infeasible', 'fires' if fires else 'silent', same))
print('  cycles found: %d; identical to the stored cycle of the corpus record: %d' % (n_found, n_same))

print()
print('=' * 20, 'B. largest products below B_n')
for n in (5, 6, 7):
    lst = wave4.enumerate_multisets(n, wave4.m_n(n))
    byprod = sorted(((D.product(ms), ms) for ms in lst), reverse=True)[:3]
    st = [x for x in w5['sharpness'] if x['n'] == n][0]
    st_sub = {tuple(s['ms']): s for s in st.get('sub_tests', [])}
    for prod, ms in byprod:
        t = time.time()
        got = wave4.enumerate_cycles(ms, n, L_MAX[n], 2.0, 1)
        dt = time.time() - t
        s = st_sub.get(tuple(ms))
        if not got:
            print('  n = %d %s product %d: no cycle within 2 s (%.2f s) | stored: %s' % (n, ms, prod, dt, s))
            continue
        cyc = [tuple(c) for c in got[0][0]]
        ok, feas, fires = test(ms, cyc)
        print('  n = %d %s product %d: cycle of length %d in %.2f s | candidate cycle %s | LP %s | Axis C %s | stored: %s'
              % (n, ms, prod, len(cyc), dt, ok, 'feasible' if feas else 'infeasible', 'fires' if fires else 'silent',
                 None if s is None else (s['L'], 'feasible' if s['feas'] else 'infeasible')))

print()
print('=' * 20, 'C. random sample, random.Random(42)')
rng = random.Random(42)
n_att = n_cyc = n_feas = 0
for n in (5, 6, 7):
    lst = wave4.enumerate_multisets(n, wave4.m_n(n))
    rng.shuffle(lst)
    st = [x for x in w5['random_multiset'] if x['n'] == n][0]
    st_res = {tuple(r['ms']): r for r in st['results']}
    for ms in lst[:5]:
        n_att += 1
        t = time.time()
        got = wave4.enumerate_cycles(ms, n, L_MAX[n], 1.5, 1)
        dt = time.time() - t
        s = st_res.get(tuple(ms))
        if not got:
            print('  n = %d %s product %d: no cycle within 1.5 s (%.2f s) | stored: %s' % (n, ms, D.product(ms), dt, s))
            continue
        n_cyc += 1
        cyc = [tuple(c) for c in got[0][0]]
        ok, feas, fires = test(ms, cyc)
        n_feas += feas
        print('  n = %d %s product %d: cycle of length %d in %.2f s | candidate cycle %s | LP %s | Axis C %s | stored: %s | corpus record: %s'
              % (n, ms, D.product(ms), len(cyc), dt, ok, 'feasible' if feas else 'infeasible', 'fires' if fires else 'silent',
                 None if s is None else (s['L'], 'feasible' if s['feas'] else 'infeasible'), (n, tuple(ms)) in stored))
print('  attempted %d, with a cycle %d, LP-feasible %d' % (n_att, n_cyc, n_feas))
