#!/usr/bin/env python3
"""Numbers quoted in sec:landscape and app:landscape-detail, read from the stored result files.

The script opens the stored JSON results of the tests described in the
catalog of failed approaches and prints the figures that the paper quotes.
It recomputes nothing except means, ranges and counts over the stored rows.

Files read (relative to the repository root):
  docs/lean_docs/topo_revival/wave{1,3,4,5,6}/*.json
  probes/sk_phase0_out/*.json
  corpus_canonical.json, witnesses/witness_n9_p7776.json

Usage (standard library only):
  python3 probes/audit_v1.2/landscape/landscape_raw_check.py > probes/audit_v1.2/landscape/landscape_raw_check.out
"""
import collections
import json
import os
import statistics as st
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', '..'))
T = os.path.join(R, 'docs', 'lean_docs', 'topo_revival')
P = os.path.join(R, 'probes', 'sk_phase0_out')


def J(*parts):
    return json.load(open(os.path.join(*parts)))


def rng(xs):
    xs = list(xs)
    return '[%.3f, %.3f] (%d rows)' % (min(xs), max(xs), len(xs))


def short(v, lim=220):
    s = v if isinstance(v, str) else json.dumps(v)
    return s if len(s) <= lim else s[:lim] + ' ...'


def ltr(ms):
    """Longest cyclic run of entries equal to 3."""
    n = len(ms)
    t = [m == 3 for m in ms]
    if not any(t):
        return 0
    if all(t):
        return n
    best = cur = 0
    for v in t + t:
        cur = cur + 1 if v else 0
        best = max(best, cur)
    return min(best, n)


def section(title, fn):
    print('## ' + title)
    try:
        fn()
    except Exception as e:  # noqa: BLE001
        print('   SECTION FAILED:', repr(e))


def s_w3():
    w3 = J(T, 'wave3', 'phaseW3_results.json')
    b = w3['balance_identity']
    r = [x['leading_over_T_ratio'] for x in b]
    print('   4-type balance identity: %d records, classes %s' % (len(b), dict(collections.Counter(x['class'] for x in b))))
    print('   mean leading_over_T_ratio = %.5f; zero on %d of %d; nonzero values %s' % (
        st.mean(r), sum(1 for v in r if v == 0), len(r), sorted(round(v, 4) for v in r if v)))
    print('   n of the records:', dict(sorted(collections.Counter(x['n'] for x in b).items())) if 'n' in b[0] else 'no n field')
    print('   regression:', short({k: v for k, v in w3['regression'].items() if k != 'beta'}, 400))


def s_w4():
    w4 = J(T, 'wave4', 'phaseW4_results.json')
    p1 = w4['p1_direction_covariant']
    v = [x['max_T_plus_Wsided_norm_T'] for x in p1]
    print('   direction-covariant 3-type identity: %d records' % len(p1))
    print('   mean max_T_plus_Wsided_norm_T = %.5f; zero on %d of %d; nonzero values %s' % (
        st.mean(v), sum(1 for z in v if z == 0), len(v), sorted(round(z, 4) for z in v if z)))
    print('   p2_regression:', short({k: x for k, x in w4['p2_regression'].items() if k != 'beta'}, 400))
    print('   p2_tautology_check:', short(w4['p2_tautology_check'], 300))
    print('   p0 (absorber witnesses): ', [(x['name'], x['ms'], sum(1 for m in x['ms'] if m == 2), x['feasible']) for x in w4['p0_results']])


def s_w5():
    w5a = J(T, 'wave5', 'phaseW5_addendum_p7_results.json')
    res = w5a['results']
    print('   nerve beta_1: %d result rows, classes %s' % (len(res), dict(collections.Counter(x['class'] for x in res))))
    for cls in sorted({x['class'] for x in res}):
        have = [x for x in res if x['class'] == cls and isinstance(x.get('nerve_beta_1'), int)]
        vals = [x['nerve_beta_1'] for x in have]
        print('   class %-6s rows with nerve_beta_1: %d of %d; range %s%s' % (
            cls, len(have), sum(1 for x in res if x['class'] == cls), (min(vals), max(vals)) if vals else None,
            '' if cls == 'sub' else '; (n, ms, beta_1): %s' % [(x['n'], x['ms'], x['nerve_beta_1']) for x in have]))
    w5 = J(T, 'wave5', 'phaseW5_results.json')
    fr = w5['forman_ricci']
    rows = [(cls, x) for cls in fr for x in fr[cls]]
    print('   Forman-Ricci rows: %s; keys %s' % ({cls: len(fr[cls]) for cls in fr}, sorted(rows[0][1].keys())))
    kv = [k for k in rows[0][1] if k.lower() in ('n_v', 'nv', 'n_vertices', 'v')]
    km = [k for k in rows[0][1] if 'mean' in k.lower()]
    if kv and km:
        pts = sorted((x[kv[0]], round(x[km[0]], 3), cls) for cls, x in rows)
        inv = sum(1 for a, b in zip(pts, pts[1:]) if b[1] < a[1])
        print('   (%s, %s, class) sorted by %s: %s' % (kv[0], km[0], kv[0], pts))
        print('   adjacent pairs in which %s decreases: %d of %d' % (km[0], inv, len(pts) - 1))
    else:
        for cls, x in rows:
            print('     ', cls, short({k: (round(v, 3) if isinstance(v, float) else v) for k, v in x.items()}, 200))


def s_w6():
    t1 = J(T, 'wave6', 'phaseW6_t1_results.json')
    print('   T1 (tube refinement): verdict %r; accuracy %.3f against baseline %.3f; %d rows' % (
        t1['verdict'], t1['accuracy_T1'], t1['accuracy_baseline'], len(t1['rows'])))
    t2 = J(T, 'wave6', 'phaseW6_t2_results.json')
    rows = t2['rows']
    print('   T2 (circulation LP without c_self edges): verdict %r' % t2['verdict'])
    print('      message:', short(t2['message'], 200))
    print('      rows %d, n of the rows %s; feasible with all edges %d; feasible without c_self %d' % (
        len(rows), dict(sorted(collections.Counter(x['n'] for x in rows).items())),
        sum(1 for x in rows if x['feas_all']), sum(1 for x in rows if x['feas_no_cself'])))
    print('      in subclass (longest ternary run <= 1): %d of %d feasible without c_self; outside: %d of %d' % (
        t2['subclass_feas_no_cself'], t2['subclass_total'], t2['nonsubclass_feas_no_cself'], t2['nonsubclass_total']))
    t3 = J(T, 'wave6', 'phaseW6_t3_results.json')
    print('   T3 (Conley-index ratios): verdict %r' % t3['verdict'])
    for cls in ('sub', 'at'):
        rows = [x for x in t3['rows'] if x['class'].startswith(cls)]
        print('      class %s: beta_1/|N| %s; beta_0/|N| %s' % (
            cls, rng(x['b1_NL'] / x['N_size'] for x in rows if x['N_size']),
            rng(x['b0_NL'] / x['N_size'] for x in rows if x['N_size'])))
    t4 = J(T, 'wave6', 'phaseW6_t4_results.json')
    print('   T4 (non-standard sheaves): verdict %r' % short(t4['verdict'], 160))
    r1 = t4['4.2.1_rows']
    print('      4.2.1: %d rows, H1 values %s' % (len(r1), dict(collections.Counter(x['H1'] for x in r1))))
    r2 = t4['4.2.2_rows']
    for cls in sorted({x['class'] for x in r2}):
        print('      4.2.2: class %-10s H1/nV %s' % (cls, rng(x['H1'] / x['nV'] for x in r2 if x['class'] == cls)))
    r3 = t4['4.2.3_rows']
    print('      4.2.3: %d rows, classes %s' % (len(r3), dict(collections.Counter(x['class'] for x in r3))))
    for x in r3:
        print('         ', short({k: v for k, v in x.items() if not isinstance(v, (list, dict))}, 200))


def s_w1():
    w1 = J(T, 'wave1', 'phaseA_results.json')
    print('   corpus:', short({k: v for k, v in w1['corpus'].items() if k != 'records'}, 300))
    for k in ('P1_pi1', 'P2_linking', 'P3_zeta_f', 'P6_cheeger'):
        d = w1[k]
        print('   %-10s verdict %r; reason: %s' % (k, d['verdict'], short(d['reason'], 200)))
        for kk, vv in d.items():
            if isinstance(vv, list) and vv and isinstance(vv[0], dict) and 'class' in vv[0]:
                print('      %s.%s: %d rows, classes %s' % (k, kk, len(vv), dict(collections.Counter(x['class'] for x in vv))))


def s_sk():
    e16 = J(P, 'e16_scc_structure_2026-04-20.json')
    print('   e16 (strongly connected components of the forced graph on the tube): %d records' % len(e16['records']))
    for n, a in sorted(e16['aggregate'].items()):
        print('      n=%s %s' % (n, {k: a.get(k) for k in ('records', 'empty_peel', 'num_nt_min', 'num_nt_max', 'min_nt_size', 'max_nt_size')}))
    e17 = J(P, 'e17_scc_local_char_2026-04-20.json')
    print('   e17 (local predicates for membership in the component):')
    for k, v in e17.items():
        if k in ('records', 'plan', 'feature_rows'):
            continue
        print('      %s = %s' % (k, short(v, 260)))
    for row in e17.get('feature_rows', []):
        if 'anchor_qv_at_dom_pair' in json.dumps(row):
            print('      feature row:', short(row, 300))
    a1 = J(P, 'a1_nearmiss_2026-04-20.json')
    print('   a1_nearmiss (target injectivity on sampled cycles): %d records, n %s, total collisions %d' % (
        len(a1['records']), dict(sorted(collections.Counter(x['n'] for x in a1['records']).items())),
        sum(x['collisions'] for x in a1['records'])))
    e19 = J(P, 'e19_a1prime_n8_n9_2026-04-20.json')
    print('   e19 (target injectivity, n = 8, 9): verdict %r; %s' % (e19['verdict'], short(e19['message'], 230)))
    for k in ('n8', 'n9'):
        print('      %s: %s' % (k, short({kk: vv for kk, vv in e19[k].items() if not isinstance(vv, (list, dict))}, 260)))
    e23 = J(P, 'e23_index_lemma_2026-04-20.json')
    print('   e23 (index-lemma statistics): verdict %r; n_sub %d, n_at %d' % (e23['verdict'], e23['n_sub'], e23['n_at']))
    fc = J(P, 'forced_closure_2026-04-20.json')
    byn = collections.defaultdict(list)
    for x in fc['records']:
        byn[x['n']].append(x['escape_rate'])
    print('   forced_closure: %d records; mean escape_rate by n: %s' % (
        len(fc['records']), {n: (round(st.mean(v), 4), len(v)) for n, v in sorted(byn.items())}))
    mc = J(P, 'r4b_min_caseC_2026-04-19.json')
    byn = collections.defaultdict(collections.Counter)
    for x in mc['records']:
        byn[x['n']][x['min_case_C']] += 1
    print('   r4b_min_caseC: histogram of min_case_C by n: %s' % {
        n: dict(sorted(c.items(), key=lambda kv: str(kv[0]))) for n, c in sorted(byn.items())})
    r4 = J(P, 'r4_edge_sink_margin_2026-04-19.json')
    neg = collections.Counter()

    def walk(obj, path, n):
        if isinstance(obj, dict):
            for k, v in obj.items():
                if k == 'margin_inner' and isinstance(v, (int, float)):
                    if v < 0:
                        neg[(path, n)] += 1
                elif isinstance(v, dict):
                    walk(v, path + '/' + k, n)
    for x in r4['records']:
        walk(x, '', x['n'])
    print('   r4_edge_sink_margin: %d records, n %s; records with margin_inner < 0 by (path, n): %s' % (
        len(r4['records']), dict(sorted(collections.Counter(x['n'] for x in r4['records']).items())), dict(sorted(neg.items()))))


def s_caseb():
    d = J(P, 'case_b_closure_debt_subset.json')
    seeds = d['per_seed']
    vecs = collections.Counter(tuple(x['seed']['ms']) for x in seeds)
    print('   seeds %d (n_subset %d); terminals summed over the seeds %d; summary %s' % (
        len(seeds), d['n_subset'], sum(x['n_terminals'] for x in seeds), short(d['summary'], 260)))
    print('   seeds with a violation: %d; searches run to completion: %d of %d' % (
        sum(1 for x in seeds if x['n_CDO_violated']), sum(1 for x in seeds if x['exhaustive']), len(seeds)))
    print('   state vectors of the seeds (vector: seeds):', {k: v for k, v in sorted(vecs.items(), key=lambda kv: (len(kv[0]), kv[0]))})
    three = sum(v for k, v in vecs.items() if sum(1 for m in k if m == 2) == 3)
    print('   seeds on a vector with three binary sites: %d; with fewer: %d; n of the seeds %s' % (
        three, sum(v for k, v in vecs.items() if sum(1 for m in k if m == 2) < 3),
        dict(sorted(collections.Counter(x['seed']['n'] for x in seeds).items()))))


def s_corpus():
    c = J(R, 'corpus_canonical.json')['records']
    print('   records by class:', dict(sorted(collections.Counter(x['class'] for x in c).items())))
    cand = [x for x in c if x['class'] in ('sub', 'sub_n9table7')]
    for label, sel in (('n = 8', lambda x: x['n'] == 8), ('n = 9', lambda x: x['n'] == 9),
                       ('n = 5, 6, 7', lambda x: x['n'] in (5, 6, 7)), ('all n', lambda x: True)):
        s = [x for x in cand if sel(x)]
        print('   candidate records at %-11s: %2d; longest ternary run <= 1 on %2d; lp_feasible true on %2d; Axis C fires on %2d' % (
            label, len(s), sum(1 for x in s if ltr(x['ms']) <= 1), sum(1 for x in s if x['lp_feasible']),
            sum(1 for x in s if x['axc_sk_nonempty'])))
    print('   candidate records at n = 9 with lp_feasible false: (ms, longest ternary run) =',
          [(x['ms'], ltr(x['ms'])) for x in cand if x['n'] == 9 and not x['lp_feasible']])
    print('   candidate multisets at n = 9:', dict(collections.Counter(tuple(sorted(x['ms'])) for x in cand if x['n'] == 9)))
    w = J(R, 'witnesses', 'witness_n9_p7776.json')
    print('   valid system at n = 9: ms %s, longest ternary run %d' % (w['ms'], ltr(w['ms'])))


print('landscape_raw_check.py')
section('wave 3: 4-type balance identity and 6-feature regression (wave3/phaseW3_results.json)', s_w3)
section('wave 4: direction-covariant 3-type identity and 10-feature regression (wave4/phaseW4_results.json)', s_w4)
section('wave 5: nerve beta_1 and Forman-Ricci curvature (wave5/*.json)', s_w5)
section('wave 6: T1-T4 (wave6/phaseW6_t*_results.json)', s_w6)
section('wave 1: ambient invariants (wave1/phaseA_results.json)', s_w1)
section('sink-kernel arc (probes/sk_phase0_out/*.json)', s_sk)
section('sampled search for a violation of target injectivity (probes/sk_phase0_out/case_b_closure_debt_subset.json)', s_caseb)
section('corpus index (corpus_canonical.json)', s_corpus)
