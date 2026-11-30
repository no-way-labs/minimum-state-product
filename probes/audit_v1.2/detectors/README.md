# Detector checks for v1.2

Scope: the section of the companion note `paper/detector_note.pdf` on the two
detectors (`sec:detector`, the circulation detector C1 and the sink-kernel
detector Axis C) and its appendix (`app:detector`); v1.0 and v1.1 had this
material in the paper. Date:
2026-11-29. Every number that v1.2 states in these two parts and that is not
copied from a stored result file comes from a script in this directory. The
output of each script is stored next to it.

All commands run from this directory. Paths in this file are relative to the
repository root unless they name a file of this directory.

## Files

| file | content |
|---|---|
| `detlib.py` | Reference implementation of both detectors, written from the definitions printed in the companion note (`def:lifted`, `sec:detector-axis-c`). Standard library only. It imports no code of the repository. |
| `cycles_97_cache.json` | Byte copy of `lean/LeanMn/LowerBound/SK/cycles_97_cache.json`, the cycle cache of the original runs (written by `probes/compute_currencies.py`). SHA-256 `02fd3f820ee06dddaf76084a8d18153e129220c6126beaaaf19683ad04a4f903`. |
| `build_corpus_cycles.py`, `corpus_cycles.json` | The cycle of each of the 97 records of `corpus_canonical.json`, in the order of the record ids, and the full rule table of the 10 valid-system records. |
| `check_corpus.py`, `check_corpus.out`, `check_corpus.json` | Both detectors recomputed on the 97 records and compared with the stored values. |
| `lp_certificates.json` | One exact certificate per record for the verdict of C1: a directed cycle of the lifted-defect graph (83 records) or a topological order (14 records). Written and verified by `check_corpus.py`. |
| `lp_resolve.py`, `lp_resolve.out`, `lp_resolve.json` | The LP solved again with the functions of the repository (scipy HiGHS). |
| `regen_candidates.py`, `regen_candidates.out` | The 87 candidate cycles regenerated from their state vectors. |
| `selection_rerun.py`, `selection_rerun.out` | The three selections of candidate cycles at n = 5, 6, 7 rerun. |
| `n9_third_multiset.py`, `n9_third_multiset.out` | The time-limited enumeration on {2^5, 3^3, 9} at n = 9 rerun. |
| `n9_orderings_rerun.py`, `n9_orderings_rerun_2e3_3e5_4.out`, `n9_orderings_rerun_2e4_3e4_6.out` | The same enumeration rerun on every ordering of {2^3, 3^5, 4} and of {2^4, 3^4, 6}. |
| `sweep_check.py`, `sweep_check.out` | Recount of the four result files of the sweeps at n = 10 and n = 11. |
| `sweep_sample_regen.py`, `sweep_sample_regen.out` | A sample of 39 probes of the sweeps regenerated and recomputed. |
| `tsided_counterexamples.py`, `tsided_counterexamples.out`, `tsided_counterexamples.json` | Candidate good cycles below 32*3^(n-4) at n = 6 and n = 7 whose lifted-defect graph is acyclic (they refute `conj:tsided` of v1.1), and a seeded random sample of candidate good cycles at n = 5, 6, 7 on which both detectors are computed. Added 2026-11-30. |
| `cycles_up_to_symmetry.py`, `cycles_up_to_symmetry.out` | The cycles of the 87 candidate records counted as sequences and up to the symmetries of the ring. Added 2026-11-30. |

## Commands

```bash
python3.13 -B build_corpus_cycles.py > build_corpus_cycles.out   # 10 s
python3 -B check_corpus.py > check_corpus.out                    # 2 s, standard library
python3.13 -B lp_resolve.py > lp_resolve.out                     # 15 s
python3.13 -B regen_candidates.py > regen_candidates.out         # 1 minute
python3.13 -B selection_rerun.py > selection_rerun.out           # 30 s
python3.13 -B n9_third_multiset.py > n9_third_multiset.out       # 7 minutes
python3.13 -B n9_orderings_rerun.py 2,2,2,3,3,3,3,3,4 > n9_orderings_rerun_2e3_3e5_4.out   # 6 minutes
python3.13 -B n9_orderings_rerun.py 2,2,2,2,3,3,3,3,6 > n9_orderings_rerun_2e4_3e4_6.out   # 9 minutes
python3 -B sweep_check.py > sweep_check.out                      # 1 s, standard library
python3.13 -B sweep_sample_regen.py > sweep_sample_regen.out     # 6 minutes
python3.13 -B tsided_counterexamples.py > tsided_counterexamples.out   # 2.5 minutes; writes tsided_counterexamples.json
python3 -B cycles_up_to_symmetry.py > cycles_up_to_symmetry.out        # 5 s, standard library
```

`python3.13` stands for an interpreter with the pins of `requirements.txt`
(numpy 2.4.0, scipy 1.17.0, z3-solver 4.16.0; the runs used Python 3.13.2).
`check_corpus.py` and `sweep_check.py` need the standard library only. The
scripts that import repository code put `docs/` and `docs/axisc/` on the
module path themselves.

## The definition that the stored verdicts use

The verdicts of C1 in `corpus_canonical.json` were computed with the function
`build_lifted_graph` of the corpus drivers
(`probes/topo_revival/wave4/probe_wave4_combined_2026-05-03.py`,
`docs/axisc/probe_strengthening1_n8_subthreshold.py`; the copies in the
wave-2, wave-3 and wave-5 drivers have the same logic). The companion note of v1.2 prints the definition that this function
implements (`def:lifted`):

- A vertex is a triple (k, q, a): a step k of the cycle, a processor q and a
  state a that q takes somewhere on the cycle, with a different from the
  state of q at step k and with the configuration c_k[q:=a] off the cycle.
- From a vertex with configuration x there is at most one edge for every
  processor p at which the rule dictionary has a move entry. The edge exists
  when the moved configuration x' is off the cycle. If p is not q-1, q or
  q+1, then p is the mover of step k and the edge goes to (k+1, q, a)
  (type transport). Otherwise the edge goes to the vertex with configuration
  x' that has the least step index (types c_left, c_self, c_right for
  p = q-1, q, q+1), and there is no edge if no vertex has configuration x'.
- The dictionary is the one read off the cycle on a candidate record and the
  full rule table on a valid-system record.

v1.0 and v1.1 printed a different edge rule (target at step k+1 only, fired
by the mover of step k only, type by the position of the mover). The stored
verdicts are not the verdicts of that rule.

## Results

`check_corpus.out`:

- The implementation written from the printed definition gives, on 97 of 97
  records, the stored number of vertices, the stored number of edges, the
  stored count of each edge type and the stored verdict of C1 (a directed
  cycle on the 83 feasible records, none on the 14 infeasible ones).
- On 97 of 97 records the edges that leave a vertex correspond one to one to
  the forced moves of its configuration that stay in the tube, and the
  lifted-defect graph has a directed cycle exactly when the forced moves
  between tube configurations have one. C1 feasible implies that Axis C fires
  on 83 of 83 records; this follows from the definition.
- No record has a directed cycle of transport edges only (this follows from
  the definition and fairness). Every feasible record has a directed cycle
  without c_self edges.
- Records that carry one and the same sequence of configurations have one
  lifted-defect graph, one verdict of C1 and sink kernels of one size.
- Axis C: every stored number (size of NG, number of forced edges, misses,
  size of the sink kernel, its ratio, the three SCC statistics) is reproduced
  on 97 of 97 records.
- The 87 candidate records carry 54 distinct sequences of configurations
  (7, 7, 4, 27, 9 at n = 5, ..., 9). 58 cycles leave a state unused.
- The 19 records at n = 5, 6, 7 are a stride sample of 8 ordered state
  vectors per n out of 26, 147 and 820; a cycle was found on 8, 7 and 4.
- Hashes. `meta.overall_hash_16` of `corpus_canonical.json`
  (`f4b017b1f57687cc`) is the first 16 hex digits of the SHA-256 of the
  compact JSON list of {id, hash, axc} with sorted keys. It is not the hash
  of the file (`c242f7272c89ca0f...`). The field `hash` of a record is the
  first 8 hex digits of the SHA-256 of the compact JSON object with keys n,
  ms, L, product, class, lp_feasible, axc_sk_nonempty, nE_lift, axc_n_edges;
  it reproduces on 96 of 97 records. Record 66 stores `238b34c7`, computed
  before its Axis C fields were filled in; the recipe gives `0e1251c8` on the
  record as stored. The 8-digit hashes of `tab:corpus-full` use the keys n,
  ms, product, nE_lift, feasible, supp_edge_type_hist with the values of
  `docs/lean_docs/topo_revival/wave4/phaseW4_results.json` and a null
  histogram on the infeasible rows; all 29 reproduce. The 16-digit
  "sub-corpus hash" `98faf429b06e5f92` of v1.1 is not reproduced by any
  recipe that we found, and v1.2 does not state it.
- The 14 records of `docs/topo_revival/farkas_certificates.json` are the 14
  infeasible records; their vertex and edge lists equal the recomputed graphs
  and their orders are valid.

`lp_resolve.out`:

- The graph of the repository function equals the graph of `detlib.py`,
  vertex list and edge list, on 97 of 97 records. The LP verdict equals the
  stored verdict on 97 of 97 records. Every returned optimum is 0/1-valued.
- The edge types in the support of the returned optimum differ from the
  stored run on 1 of the 29 records of `tab:corpus-full` (state vector
  (2,3,3,2,3,2): 3 c_self edges instead of 2). The support histogram is a
  property of the optimum that the solver returns, not of the record.
- The reversed sequence is a candidate cycle on 7 of the 19 core records.
- The three variants of the wave-3 driver (33 runs on 11 records) change no
  verdict.
- The rule tables and good cycles of the 10 valid-system records equal the
  output of the builders: `docs/verify_witnesses.py` for the 4 absorbers and
  `build_clb_witness_v2` for the 6 ternary-strip records.

`check_corpus.out`, section 9: under the edge rule printed in v1.0 and v1.1
(target at step k+1, fired by the mover of step k) the graph has a directed
cycle on 0 of 97 records. This holds for two readings of that text: the mover
fires as the dictionary says at the context present; or, in addition, the
mover may write the value that it writes on the cycle.

`regen_candidates.out`: the enumerator of the repository, run on the state
vector of each of the 87 candidate records, returns the stored cycle on 87 of
87 (54 s in total; the slowest records took 6.3 s of an original limit of 8 s
and 8.5 s of an original limit of 15 s). Which state vectors contribute a
record depends on these limits and on the speed of the machine.

`selection_rerun.out`:

- The stride sample at n = 5, 6, 7 returns 19 cycles, identical to the 19
  core records. No cycle within 2 s on (2,2,8,2,2,2) and on four vectors at
  n = 7. One record, (2,3,2,2,5,2,3), needed 1.84 s of the 2 s.
- Largest products below B_n: three cycles at product 80 (n = 5), two at
  product 256 (n = 6), none at n = 7 (product 832); the five are LP-feasible.
- Seeded random sample: 15 vectors, 12 cycles, 12 LP-feasible. All verdicts
  equal those stored in
  `docs/lean_docs/topo_revival/wave5/phaseW5_results.json`.

`n9_third_multiset.out`: no cycle within 15 s on any of the 28 orderings of
{2^5, 3^3, 9} (420 s). This is a statement about the limit and the search
order. The all-binary cycle of length 18 is a candidate cycle on these state
vectors (`sweep_sample_regen.out`, last block).

`n9_orderings_rerun_*.out`: with the same limit the enumerator returns a
cycle on 5 of the 28 orderings of {2^3, 3^5, 4} and on 4 of the 38 orderings
of {2^4, 3^4, 6}. These are the nine orderings of the corpus records, and the
nine cycles are identical to the stored ones. The slowest of the nine took
8.6 s of the 15 s.

`sweep_check.out` (recount of the stored files):

- n = 10: 291 multisets; DFS 106 probes on 77 multisets; SMT 214 probes;
  320 probes, Axis C fires on all.
- n = 11: 564 multisets; DFS 112 probes on 90 multisets; SMT 473 probes and
  one multiset without a result ([2^8,4,4,6], nine solver calls at the 90 s
  limit); 585 probes on 563 multisets, Axis C fires on all.
- Every SMT probe has L = 2n, a dictionary of 6n entries and the sink-kernel
  statistics of the DFS probe on (2,...,2): |SK| = 1004, 4 SCCs, largest 504
  at n = 10; 2024, 4, 924 at n = 11. Three DFS probes at n = 10 and nine at
  n = 11 have the same length and statistics. A closed cycle in which every
  processor moves has length at least 2n, and at length 2n every processor
  takes exactly two states.
- The 90 s limit of the SMT search is per solver call (per cycle length), not
  per multiset: 39 multisets at n = 11 took more than 90 s in total.
- The files store verdicts and statistics. They store no cycle.

`sweep_sample_regen.out`: 28 DFS probes and 11 SMT probes regenerated; each
regenerated cycle is a candidate cycle and reproduces every stored number of
its probe. Ten of the 11 SMT cycles use the states 0 and 1 only; the eleventh
uses two states per processor that are not all 0 and 1 (the solver returns
one of many models). The all-binary cycle of length 2n is a candidate cycle
with a nonempty sink kernel on [2^8,4,4,6] at n = 11, on the multiset
{2^3,3^6,4} at n = 10 and on the state vector of the valid system at n = 10.

## Known defects of shipped files that these checks met

- `docs/axisc/probe_axisc_n10_sweep.py` stops with
  `NameError: name 'ROOT' is not defined` unless `--out` is given.
- `docs/topo_revival/exact_check.py` checks a file of LP solutions. No such
  file is stored and no driver calls the script. Its `--self-test` passes.
- `docs/topo_revival/farkas_verify.py` exits with the number of failing
  records, not with the number of violated edges.
- The cache `cycles_97_cache.json` holds 97 records. One of them, a cycle on
  (2,2,2,2,3,3,2,5) with L = 22, is not a corpus record. The corpus record on
  this multiset is (2,2,2,2,2,3,3,5) with L = 46 (id 66).
  `build_corpus_cycles.py` regenerates it; `check_corpus.py` confirms that
  the regenerated cycle reproduces every stored number of record 66.
- The drivers `probes/topo_revival/wave*/probe_*.py` and
  `docs/axisc/probe_strengthening1_n8_subthreshold.py` look for `verifier.py`
  in directories outside the repository. They run when `docs/` is on the
  module path (`PYTHONPATH=docs`).

## Cycles with an acyclic lifted-defect graph below the reference product (2026-11-30)

`tsided_counterexamples.out`. The statement that v1.1 posed as `conj:tsided`
(for n = 5, ..., 8, the lifted-defect graph without its c_self edges has a
directed cycle on every candidate good cycle on a state vector with product
below 32*3^(n-4)) is false at n = 6 and at n = 7. The same holds for the
statement of the Lean declaration `peelTube_nonempty_small_n`
(`lean/KNOWN_ISSUES.md`, point 9).

- Two cycles come from a random search of the audit of v1.2: cycle A at
  n = 6 on (3,2,3,3,2,2), product 216 < 288, L = 23 (139 vertices, 158
  edges), and cycle B at n = 7 on (3,3,2,3,3,2,2), product 648 < 864, L = 23
  (197 vertices, 173 edges).
- The script runs a seeded randomized depth-first search of its own (seed
  20261130, 12000 attempts, state vectors with entries 2 to 6 and product
  below 32*3^(n-4), n drawn from (5, 6, 6, 7), no time limit). It returns
  7788 distinct candidate good cycles: 2785 at n = 5, 3879 at n = 6, 1124 at
  n = 7. The lifted-defect graph is acyclic on 0, 9 and 8 of them. n = 8 is
  not sampled.
- Each of the 19 cycles (A, B and the 17 of the sample) is checked three
  ways: with the implementation in the script (candidate good cycle in the
  sense of `def:record`; lifted-defect graph of `def:lifted`; no directed
  cycle in the graph, in its T+sided subgraph, or in the forced graph on the
  tube), with `detlib.py` (same graph, `find_directed_cycle` returns None, a
  topological order is found and verified), and with `build_lifted_graph` and
  `solve_circulation_lp` of the wave-4 corpus driver (same vertex and edge
  lists, LP infeasible). All 19 are confirmed.
- The 19 cycles are 15 cycles up to rotation and reflection of the ring,
  renaming of states and choice of start. The 10 at n = 6 lie on rotations
  and reflections of the ring (3,2,3,3,2,2) and have L = 21, 22, 23. The 9
  at n = 7 have products 576, 648, 720, 768 and L from 23 to 34. Five of
  them, all at n = 7, lie on state vectors with no two cyclically adjacent
  entries 3 (the restricted class of `app:lndsc-topo`). These five cycles
  refute, as a statement on all candidate good cycles, the conjecture of v1.1
  on this class (a feasible flow of the circulation LP on transport and sided
  edges alone).
- Axis C: the sink kernel is nonempty on all 7788 cycles of the sample and
  on the 19 cycles. None of the 19 is the good cycle of a valid system.

The sample is not exhaustive and says nothing about n = 5 or n = 8 beyond
the counts above. The output has no timing lines; a rerun gives the same
file.

`cycles_up_to_symmetry.out`. The 87 candidate records carry 54 distinct
sequences of configurations (7, 7, 4, 27, 9 at n = 5, ..., 9) and 47 cycles
up to the symmetries of the ring (5, 7, 4, 23, 8). The 83 LP-feasible records
carry 50 sequences and 43 cycles up to symmetry. The 19 core records carry 18
sequences and 16 cycles up to symmetry; the 78 candidate records at n <= 8
carry 45 and 39. Nineteen records at n = 8 carry one cycle of length 16 on
the states 0 and 1.
