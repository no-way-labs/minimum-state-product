# Audit v1.2: failed-approach catalog, cycle-level quantities, ARG's bound, related work

Scripts and outputs behind the numbers of `sec:landscape` and
`app:landscape-detail` of the companion note (`paper/detector_note.tex`), of
`sec:lower-arg` and `sec:related` of `paper/main.tex`, and behind the
all-binary lower bound. Run every command
from the repository root. Each `.out` file is the standard output of the
command above it, run on 2026-11-29.

## 1. Cycle-level quantities (`tab:currency-reframe`)

```bash
python3 probes/audit_v1.2/landscape/currency_table.py > probes/audit_v1.2/landscape/currency_table.out
```

Standard library only, under 1 s. The script recomputes the six quantities
from the 97 cycles of `lean/LeanMn/LowerBound/SK/cycles_97_cache.json`. Its
header defines each quantity and each column of the table. It also prints:

- the comparison with the values stored in April 2026 (`currencies_97.csv`,
  `phase1_separation_summary.json`);
- the comparison of the cache with `corpus_canonical.json` (96 of 97 records
  agree on n, ordered state vector and L);
- the row `T_mu`, which the stored report does not contain (its row is `L`);
- for n = 9, the value of each quantity on the strip record and on the nine
  candidate records;
- the walk of the good cycle of `witnesses/witness_n9_p7776.json` (L = 64,
  T_mu = 64).

## 2. Numbers read from stored result files

```bash
python3 probes/audit_v1.2/landscape/landscape_raw_check.py > probes/audit_v1.2/landscape/landscape_raw_check.out
```

Standard library only, under 1 s. The script opens the stored JSON results
under `docs/lean_docs/topo_revival/` and `probes/sk_phase0_out/` and prints
the figures that the catalog quotes. It computes means, ranges and counts
over the stored rows and nothing else.

## 3. Circulation LP with and without c_self edges

```bash
python3 probes/audit_v1.2/landscape/lp_restricted_check.py > probes/audit_v1.2/landscape/lp_restricted_check.out
```

Needs numpy and scipy (run here with Python 3.13.2, numpy 2.4.0, scipy
1.17.0), 2 s. Floating-point LP (HiGHS, tolerance 1e-9). The script rebuilds
the lifted-defect graph of each of the 97 cached cycles and solves the LP on
all edges and the LP without c_self edges. Two stored results serve as checks:
the field `lp_feasible` of `corpus_canonical.json` (96 matched records, no
disagreement) and `docs/lean_docs/topo_revival/wave6/phaseW6_t2_results.json`
(19 records, equal on vertices, edges and both verdicts).

Result used in the companion note (`app:lndsc-topo`, item 5): the LP without
c_self edges is feasible on all 58
candidate records of the subclass "longest cyclic run of entries 3 at most 1"
at n = 8 and 9 (68 candidate records), and on all 74 such records at
n = 5..9 (87 candidate records). The two LPs give the same verdict on each of
the 97 records.

The script `docs/topo_revival/longest_ter_run_restricted_check.py`, which
produced the count 58 in April 2026, reads `phase1_n8_sub_corpus.json`. That
file is not in the release, and the script does not run from it.

## 4. The all-binary vector (2, ..., 2)

```bash
python3 probes/audit_v1.2/landscape/all_binary_lower_bound.py > probes/audit_v1.2/landscape/all_binary_lower_bound.out
```

Needs kissat on PATH (run here with kissat 4.0.4), under 1 minute.

- Part A: complete SAT runs with `probes/satlab/sat_valid_system.py`
  (function `decide`, rank width ceil(log2(prod m))). UNSATISFIABLE on
  (2, ..., 2) for n = 4, ..., 10. Controls: SATISFIABLE and verified on
  (2,2,2) and on (2,2,2,3). The wrapper keeps the DIMACS text in memory and
  passes it to kissat on standard input; the encoder and the decision
  function are unchanged. The same runs with files on disk are
  `python3 probes/satlab/sat_valid_system.py 2,2,2,2`, and so on for each
  vector. The solve times in the output vary between runs.
- Part B: the bad cycle of single moves in the proof of Tchuente (1981),
  Proposition 2.1, checked for n = 4, ..., 12. For n >= 5 the walk closes,
  every mover is privileged by the entries that the good cycle forces, and
  the configuration 0 0 1^(n-3) 0 has two privileged sites.
- Part C: Dijkstra's K-state ring with K = n - 1 is valid under single moves
  and not valid under moves of subsets of the privileged sites, for
  (n, K) = (3, 2), (4, 3), (5, 4).

With every m_i >= 2, a state vector other than (2, ..., 2) has product at
least 3 * 2^(n-1). The exclusion of (2, ..., 2) for n >= 5 is therefore the
bound M_n >= 3 * 2^(n-1), which is the same statement as M_n > 2^n.

## 5. ARG's functional

```bash
python3 docs/arg_lcm/arg_lcm_finite_checks.py
```

Standard library only, under 1 s; ends with `OVERALL: CONFIRMED`. It prints 6
orderings at n = 8 and 10 at n = 9 of {2^3, 4, 3^(n-4)} with no two binary
entries adjacent, up to rotation and reflection, and the four value sets
quoted in `sec:lower-arg`: `global_lcm` [12] at both n; `per_arc_min_lcm`
[3, 12] at both n; `per_arc_max_lcm` [12] at both n; `block_products`
[3, 4, 9, 12, 27, 36] at n = 8 and [3, 4, 9, 12, 27, 36, 81, 108] at n = 9.

## 6. Walk rules (the 26% figure of `app:lndsc-peel`)

```bash
python3 probes/probe_sk_smart_walk_2026-04-20.py
```

2 minutes, standard output only. `smart_walk_rerun.out` holds the last lines
of one run. The number of records depends on a time limit of the cycle
enumeration (1891 in this run), so the counts vary between runs.

## 7. Bibliography

```bash
python3 probes/audit_v1.2/landscape/bib_check.py > probes/audit_v1.2/landscape/bib_check.out
```

Needs network access (Crossref, DataCite, HAL, arXiv). The script prints the
record of each entry of `paper/references.bib` that has a DOI and of the new
entries. In the stored run the Crossref requests for three records failed in
all four rounds: `BlinLeBouderPetit2024`, `KlinkhamerEbnenasir2013` and the
direct request for the mathlib paper. The mathlib record is in the title
search of the same output. The data of `BlinLeBouderPetit2024` (pages
101-118, volume 14662, DOI) were read on the same day in the HAL record
hal-04448960. `BeauquierDebas1995` has no DOI and was not consulted.

## 8. Size of the research record

Counted on 2026-11-30, without the v1.2 audit scripts in `probes/audit_v1.2/`:

| quantity | command | result |
|---|---|---|
| Python files under `probes/` | `find probes -name '*.py' -type f -not -path '*/audit_v1.2/*' \| wc -l` | 2,199 |
| lines in these files | `find probes -name '*.py' -type f -not -path '*/audit_v1.2/*' -print0 \| xargs -0 cat \| wc -l` | 644,491 |
| Python files at the top level of `probes/` | `find probes -maxdepth 1 -name '*.py' -type f \| wc -l` | 2,005 |
| Python files in `probes/gpt/` | `find probes/gpt -name '*.py' -type f \| wc -l` | 80 (66 probes and 14 tests in `probes/gpt/tests/`) |
| exploration logs | `ls exploration_logs \| wc -l` | 30 |
| logged explorations | `cat exploration_logs/*.md \| grep -c '^## Exploration'` | 721 |
| Lean files outside `.lake` and the attic directories | `find lean -name '*.lean' -type f -not -path '*/.lake/*' -not -ipath '*/attic/*' \| wc -l` | 50 files, 28,728 lines |
| Lean files in the attic directories | `find lean -name '*.lean' -type f -not -path '*/.lake/*' -ipath '*/attic/*' \| wc -l` | 101 files, 78,845 lines |

With `probes/audit_v1.2/` the first two counts were 2,206 and 644,419 at the
time of the count; they grow as audit scripts are added.
