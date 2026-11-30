"""Rerun of the candidate-cycle enumeration at n = 9 on every ordering, up to
rotation and reflection, of one multiset of product 7776, with the enumerator
of the repository and the limits of the original run (15 s per ordering,
L_max = 54).  The orderings on which a cycle is returned are compared with the
records of the corpus.

Usage: python3.13 -B n9_orderings_rerun.py 2,2,2,3,3,3,3,3,4 > n9_orderings_rerun_2e3_3e5_4.out
       python3.13 -B n9_orderings_rerun.py 2,2,2,2,3,3,3,3,6 > n9_orderings_rerun_2e4_3e4_6.out
(at most 7 and 10 minutes)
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

BUDGET_S = 15.0
L_MAX = 54
target = tuple(int(x) for x in sys.argv[1].split(','))
recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
corpus = {tuple(r['ms']): r for r in recs if r['n'] == 9 and r['class'] == 'sub_n9table7'
          and tuple(sorted(r['ms'])) == tuple(sorted(target))}
reps = sorted(psub.canonical_orderings(tuple(sorted(target))))
print('multiset', tuple(sorted(target)), '| orderings up to rotation and reflection:', len(reps),
      '| corpus records on this multiset:', len(corpus), '| limit %.0f s per ordering, L_max %d' % (BUDGET_S, L_MAX), flush=True)
t0 = time.time()
found = []
for j, o in enumerate(reps, 1):
    t = time.time()
    c = psub.enumerate_cycles(list(o), 9, L_MAX, BUDGET_S, 1)
    dt = time.time() - t
    if c:
        found.append(o)
        same = o in corpus and [list(x) for x in c[0][0]] == [list(x) for x in corpus[o]['cycle']]
        print('  [%2d/%d] %s -> cycle of length %d in %.1f s | corpus record: %s | identical to the corpus cycle: %s'
              % (j, len(reps), o, len(c[0][0]), dt, o in corpus, same), flush=True)
    else:
        print('  [%2d/%d] %s -> no cycle within the limit (%.1f s) | corpus record: %s' % (j, len(reps), o, dt, o in corpus), flush=True)
print('orderings with a cycle within the limit: %d of %d; total %.0f s' % (len(found), len(reps), time.time() - t0))
print('these orderings are exactly the corpus orderings of this multiset:', set(found) == set(corpus))
