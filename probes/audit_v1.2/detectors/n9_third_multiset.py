"""Budget-limited rerun of the candidate-cycle enumeration on the multiset
{2^5, 3^3, 9} at n = 9 (product 7776): every ordering up to rotation and
reflection, with the enumerator of the repository and the parameters of the
original run (docs/axisc/phase1_n8_summary.md: 15 s per ordering, L_max = 54).

The outcome "no cycle within the budget" is a statement about the budget.  It is
not a statement about the multiset.

Usage: python3.13 -B n9_third_multiset.py > n9_third_multiset.out   (about 7 minutes)
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'docs'))
import verifier  # noqa: F401,E402  (pins the copies under docs/)
import verify_witnesses  # noqa: F401,E402
sys.path.insert(0, os.path.join(ROOT, 'docs', 'axisc'))
import probe_strengthening1_n8_subthreshold as psub  # noqa: E402

BUDGET_S = 15.0
L_MAX = 54
target = (2, 2, 2, 2, 2, 3, 3, 3, 9)
reps = sorted(psub.canonical_orderings(target))
print('multiset', target, '| orderings up to rotation and reflection:', len(reps),
      '| budget %.0f s per ordering, L_max %d' % (BUDGET_S, L_MAX), flush=True)
t0 = time.time()
found = 0
for j, o in enumerate(reps, 1):
    t = time.time()
    c = psub.enumerate_cycles(list(o), 9, L_MAX, BUDGET_S, 1)
    found += bool(c)
    print('  [%2d/%d] %s -> %s (%.1f s)' % (j, len(reps), o, 'cycle of length %d' % len(c[0][0]) if c else 'no cycle within the budget',
                                           time.time() - t), flush=True)
print('orderings with a cycle within the budget: %d of %d; total %.0f s' % (found, len(reps), time.time() - t0))
