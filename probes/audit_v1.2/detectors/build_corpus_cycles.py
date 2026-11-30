"""Writes corpus_cycles.json: the candidate good cycle of each of the 97 records of
corpus_canonical.json, in the order of the record ids.

Sources
-------
* 96 records: cycles_97_cache.json in this directory, a byte copy of
  lean/LeanMn/LowerBound/SK/cycles_97_cache.json (written by
  probes/compute_currencies.py).  A cache record is matched to a corpus record by
  (n, state vector, cycle length).
* Record 66, state vector (2,2,2,2,2,3,3,5), L = 46: no stored cycle exists.  It is
  regenerated here with the enumerator of the repository,
  docs/axisc/probe_strengthening1_n8_subthreshold.enumerate_cycles(ms, 8, 48, budget, 1),
  the call of build_sub_corpus_n8.  The enumerator is a depth-first search in a fixed
  order and returns its first cycle; the budget is a wall-clock limit only.
* One of the 97 records of the cache, (2,2,2,2,3,3,2,5) with L = 22, is not a record
  of corpus_canonical.json and is left out.

For the 10 valid-system records the file also stores the full rule table ("table"),
which is the dictionary that the stored verdicts of these records were computed with.

Usage (from any directory; needs numpy and scipy only because the repository module
imports them):
    python3.13 -B build_corpus_cycles.py
"""
import hashlib
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402

BUDGET_S = 300.0


def regenerate_66():
    sys.path.insert(0, os.path.join(ROOT, 'docs'))
    import verifier  # noqa: F401  (pins the copies under docs/ before the probe edits sys.path)
    import verify_witnesses  # noqa: F401
    sys.path.insert(0, os.path.join(ROOT, 'docs', 'axisc'))
    import probe_strengthening1_n8_subthreshold as psub
    ms = [2, 2, 2, 2, 2, 3, 3, 5]
    t0 = time.time()
    found = psub.enumerate_cycles(ms, 8, 48, BUDGET_S, 1)
    dt = time.time() - t0
    if not found:
        raise SystemExit('no cycle regenerated for record 66 within %.0f s' % BUDGET_S)
    cycle, movers, det = found[0]
    return [list(c) for c in cycle], dt


def main():
    cache_path = os.path.join(HERE, 'cycles_97_cache.json')
    orig_path = os.path.join(ROOT, 'lean', 'LeanMn', 'LowerBound', 'SK', 'cycles_97_cache.json')
    raw = open(cache_path, 'rb').read()
    print('cycles_97_cache.json sha256', hashlib.sha256(raw).hexdigest())
    print('byte-identical to lean/LeanMn/LowerBound/SK/cycles_97_cache.json:',
          raw == open(orig_path, 'rb').read())
    cache = json.loads(raw)
    canon = json.load(open(os.path.join(ROOT, 'corpus_canonical.json')))['records']
    by_key = {}
    for r in cache:
        by_key[(r['n'], tuple(r['ms']), r['L'])] = r
    print('cache records', len(cache), 'distinct keys', len(by_key))
    out = []
    used = set()
    for cr in canon:
        key = (cr['n'], tuple(cr['ms']), cr['L'])
        rec = {'id': cr['id'], 'class': cr['class'], 'n': cr['n'], 'ms': cr['ms'], 'L': cr['L'],
               'product': cr['product']}
        if key in by_key:
            c = by_key[key]
            used.add(key)
            assert c['class'] == cr['class']
            rec['source'] = 'cycles_97_cache.json'
            rec['cycle'] = c['cycle']
            if cr['class'] in ('at_smallN', 'at_clb'):
                tab = D.parse_table(c['det'])
                rec['table'] = sorted([list(k) + [v] for k, v in tab.items()])
        else:
            assert cr['id'] == 66, cr['id']
            cyc, dt = regenerate_66()
            print('record 66 regenerated in %.1f s, L = %d' % (dt, len(cyc)))
            assert len(cyc) == cr['L']
            rec['source'] = 'regenerated: probe_strengthening1_n8_subthreshold.enumerate_cycles(ms, 8, 48, budget, 1)'
            rec['cycle'] = cyc
        ok, rep = D.is_candidate_cycle(rec['ms'], rec['cycle'])
        assert ok, (rec['id'], rep)
        assert len(rec['cycle']) == rec['L']
        out.append(rec)
    left = [k for k in by_key if k not in used]
    print('cache records not in the corpus:', left)
    assert [r['id'] for r in out] == list(range(1, 98))
    dst = os.path.join(HERE, 'corpus_cycles.json')
    with open(dst, 'w') as f:
        json.dump(out, f, separators=(',', ':'))
        f.write('\n')
    print('wrote', os.path.relpath(dst, ROOT), 'records', len(out),
          'sha256', hashlib.sha256(open(dst, 'rb').read()).hexdigest())


if __name__ == '__main__':
    main()
