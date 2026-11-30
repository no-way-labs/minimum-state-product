"""Counts the cycles of the 87 candidate records of the corpus two ways:
as distinct sequences of configurations, and up to the symmetries of the ring
(rotation and reflection of the ring, renaming of the states of each
processor, choice of the starting step).

Usage: python3 -B cycles_up_to_symmetry.py > cycles_up_to_symmetry.out
(standard library only)
"""
import json
import os
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import detlib as D  # noqa: E402


def canon(seq):
    L, n = len(seq), len(seq[0])
    best = None
    for refl in (0, 1):
        for rot in range(n):
            perm = [((-i if refl else i) + rot) % n for i in range(n)]
            tr = [tuple(c[perm[i]] for i in range(n)) for c in seq]
            for sh in range(L):
                maps = [{} for _ in range(n)]
                o = tuple(tuple(maps[i].setdefault(tr[(sh + j) % L][i], len(maps[i]))
                                for i in range(n)) for j in range(L))
                if best is None or o < best:
                    best = o
    return best


def main():
    recs = json.load(open(os.path.join(HERE, 'corpus_cycles.json')))
    cand = [r for r in recs if not r['class'].startswith('at_')]
    print('records: %d, candidate records: %d, classes of the corpus file: %s'
          % (len(recs), len(cand), dict(sorted(Counter(r['class'] for r in recs).items()))))
    seq_of, cls_of, feas = {}, {}, {}
    cache = {}
    for r in cand:
        seq = tuple(tuple(c) for c in r['cycle'])
        if seq not in cache:
            det, conf = D.det_of(list(seq))
            assert conf == 0 and D.is_candidate_cycle(r['ms'], list(seq))[0]
            V, _, E = D.lifted_graph(r['ms'], list(seq), det)
            cache[seq] = (canon(seq), D.find_directed_cycle(len(V), E) is not None)
        seq_of[r['id']] = seq
        cls_of[r['id']], feas[r['id']] = cache[seq]

    def count(rs, label):
        seqs = {seq_of[r['id']] for r in rs}
        classes = {cls_of[r['id']] for r in rs}
        fr = [r for r in rs if feas[r['id']]]
        print('%s: %d records, %d distinct sequences, %d cycles up to symmetry; '
              'LP-feasible: %d records, %d sequences, %d up to symmetry'
              % (label, len(rs), len(seqs), len(classes), len(fr),
                 len({seq_of[r['id']] for r in fr}), len({cls_of[r['id']] for r in fr})))

    count(cand, 'all candidate records')
    for n in sorted({r['n'] for r in cand}):
        count([r for r in cand if r['n'] == n], '  n = %d' % n)
    count([r for r in cand if r['n'] <= 7], 'core records (n = 5, 6, 7)')
    count([r for r in cand if r['n'] <= 8], 'candidate records at n <= 8')
    print()
    print('records per sequence, largest first:',
          sorted(Counter(seq_of[r['id']] for r in cand).values(), reverse=True)[:5])
    by_seq = defaultdict(list)
    for r in cand:
        by_seq[seq_of[r['id']]].append(r)
    big = max(by_seq.values(), key=len)
    print('largest group: %d records at n = %d, L = %d, states used %s, state vectors %s ... %s'
          % (len(big), big[0]['n'], big[0]['L'],
             sorted({x for c in big[0]['cycle'] for x in c}),
             min(tuple(r['ms']) for r in big), max(tuple(r['ms']) for r in big)))
    print()
    print('distinct sequences that are one cycle up to symmetry (record ids and state vectors):')
    by_cls = defaultdict(set)
    for r in cand:
        by_cls[cls_of[r['id']]].add(seq_of[r['id']])
    for cls, seqs in by_cls.items():
        if len(seqs) > 1:
            print('  ', [[(r['id'], tuple(r['ms'])) for r in by_seq[s]] for s in seqs])


if __name__ == '__main__':
    main()
