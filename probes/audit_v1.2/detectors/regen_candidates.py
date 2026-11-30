"""Regenerates the cycle of each of the 87 candidate records of the corpus from its
state vector alone, with the enumerator of the repository
(docs/axisc/probe_strengthening1_n8_subthreshold.enumerate_cycles, a depth-first
search in a fixed order that returns its first cycle), and compares it with the
cycle stored in corpus_cycles.json.

Cycle-length caps are those of the original drivers: 40, 24, 18 at n = 5, 6, 7
(wave-4 driver), 48 at n = 8 and 54 at n = 9.  The time limit here is 300 s per
record; the original limits were 2 s (n <= 7), 8 s (n = 8) and 15 s (n = 9), and
the column "time" shows which records are close to them on this machine.

Usage: python3.13 -B regen_candidates.py > regen_candidates.out   (a few minutes)
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'docs'))
import verifier  # noqa: F401,E402
import verify_witnesses  # noqa: F401,E402
sys.path.insert(0, os.path.join(ROOT, 'docs', 'axisc'))
import probe_strengthening1_n8_subthreshold as psub  # noqa: E402

L_MAX = {5: 40, 6: 24, 7: 18, 8: 48, 9: 54}
ORIGINAL_LIMIT = {5: 2.0, 6: 2.0, 7: 2.0, 8: 8.0, 9: 15.0}
recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
T0 = time.time()
n_same = 0
n_tot = 0
over = []
for r in recs:
    if not r['class'].startswith('sub'):
        continue
    n_tot += 1
    t = time.time()
    g = psub.enumerate_cycles(list(r['ms']), r['n'], L_MAX[r['n']], 300.0, 1)
    dt = time.time() - t
    same = bool(g) and [list(c) for c in g[0][0]] == [list(c) for c in r['cycle']]
    n_same += same
    if dt > ORIGINAL_LIMIT[r['n']]:
        over.append((r['id'], tuple(r['ms']), round(dt, 1)))
    print('id %2d n=%d %s L=%d: regenerated %s, identical to the stored cycle: %s, time %.2f s (original limit %.0f s)'
          % (r['id'], r['n'], tuple(r['ms']), r['L'], 'L=%d' % len(g[0][0]) if g else 'no cycle', same, dt, ORIGINAL_LIMIT[r['n']]), flush=True)
print('candidate records: %d; regenerated identically: %d; total %.0f s' % (n_tot, n_same, time.time() - T0))
print('records that took longer than the original limit on this machine:', over)
