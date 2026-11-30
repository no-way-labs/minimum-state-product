# Correction to v1.0

This notice applies to v1.1 (corrected) of the paper and of this repository,
dated 2026-11-29. The corrected paper is `paper/main.pdf`, "Minimum State
Products on Dijkstra's Token Ring: Small-n Values and the Upper Bound
32·3^(n-4) through n = 10". M_n is the least product of the state counts over
the valid self-stabilizing token rings on n sites in Dijkstra's central-daemon
model.

## What v1.0 claimed

1. Exact values M_3 = 8, M_4 = 24, M_5 = 96, M_6 = 288, M_7 = 864, M_8 = 2592
   and M_9 = 8748. For n = 5, ..., 9 the lower bounds were stated as backed by
   replayable certificates from the exhaustive search of Appendix C.
2. No valid system with product 7776 at n = 9, a ratio M_9/M_8 = 27/8, and a
   crossover ("phase transition") between two families of systems at n = 9.
3. A conjecture M_n = 4·3^(n-2) for all n ≥ 9, with the Axis C detector sweeps
   at n = 10 and n = 11 presented as support for its lower-bound half.

## What is retracted

1. **M_9 = 8748 and the large-n conjecture are false.** Valid systems exist
   with product 7776 at n = 9 and 23328 at n = 10. Hence M_9 ≤ 7776 and
   M_10 ≤ 23328, and the bound M_n ≥ 4·3^(n-2) fails at n = 9 and at n = 10.
   The statements that rest on it are withdrawn: the n = 9 row of the table of
   exact values, the non-existence theorem at product 7776, the ratio 27/8,
   the crossover at n = 9, and the reading of the Axis C sweeps as support for
   a lower bound.
2. **M_6 = 288, M_7 = 864 and M_8 = 2592 are upper bounds only.** v1.0 stated
   these values as certificate-backed. The certificates were never generated.
   For n = 6, 7, 8 this release establishes M_n ≤ 32·3^(n-4) and no matching
   lower bound.

3. **The cycle lengths of the ternary-strip systems were misreported.** v1.0
   gave L = n^2 - 2n + 8 for the CLB systems and L = (n+2)(n+3)/2 - 5 for the
   CUP-2 systems. Both families have the same good cycle, of length
   L = 3n - 2. The two expressions count a larger set: the configurations from
   which exactly one processor is privileged along every execution. The
   validity of these systems and the bound M_n ≤ 4·3^(n-2) are not affected.
   Check: `cd probes && python3 strip_cycle_stats.py 5 10`.

## The two new systems

| n | state vector | product | v1.0 value 4·3^(n-2) | good cycle length | firings per site |
|---|---|---|---|---|---|
| 9 | (2,2,3,4,3,3,3,3,2) | 7776 = 32·3^5 | 8748 | 64 | [2,6,14,16,6,6,7,5,2] |
| 10 | (2,2,3,4,3,3,3,3,3,2) | 23328 = 32·3^6 | 26244 | 71 | [2,6,14,16,6,6,9,7,3,2] |

The n = 9 system has 7712 bad configurations, and its longest bad path has
125 moves. The rule tables are in `witnesses/witness_n9_p7776.json` and
`witnesses/witness_n10_p23328.json`. Three independent checks accept both
systems:

- `docs/verify_witnesses.py`, the verifier of v1.0, unchanged;
- a second graph verifier, `sat_valid_system.verify` in `probes/satlab/`;
- the Lean kernel, in the project `lean-counterexample/` (Lean 4.28.0, no
  Mathlib, no dependencies, `decide +kernel`, no `native_decide`, no `sorry`,
  axioms `propext` and `Quot.sound` only). The theorems are
  `TokenRing.N9.n9_valid`, `TokenRing.N9.M9_le_7776`,
  `TokenRing.N10.n10_valid` and `TokenRing.N10.M10_le_23328`.

One command runs the first two checks. It needs only the Python 3 standard
library and takes a few seconds:

```
python3 probes/satlab/verify_new_witnesses.py
```

The Lean check took 95 s for n = 9 and 318 s for n = 10 on a laptop:

```
cd lean-counterexample && lake build TokenRing.Model && lake build TokenRing.N9Counterexample && lake build TokenRing.N10Counterexample
```

## Why v1.0 was wrong

**The n = 9 lower bound came from a time-limited search.** It was produced by
targeted computational probes that ran under a limit of 600 s per orientation
(`probes/n9_sweep.py`, log in `probes/n9_sweep_results.txt`), and not by the
Appendix C rejection stream. An orientation on which the search found nothing
within the limit was recorded as failing. A timeout is not a rejection
certificate. The paper's own remark on the proof obligation
(`rem:proof-obligation`) excludes this inference.

**The Appendix C search was never run for n ≥ 6.** At n = 5 it was run on one
of the six classes of state vectors. Stored rejection results exist for three
inputs: n = 3, where there is nothing to check; (2,2,2,2) at n = 4, with 16
candidate cycles and 4096 completions; and (2,2,2,2,2) at n = 5, with 32
candidate cycles and 32768 completions. The coverage manifest with hash
`f684ed53216a0d7f` certifies the enumeration of the search space only. Its
fields for candidate cycles, rejections and wall clock hold the string
`pending_full_search`. The shipped driver also caps the length of a candidate
cycle at max(3n, 2P/n), where P is the product. This cap is not among the
stated pruning rules and has no soundness argument.

## What stands

- The Lean theorems of v1.0: M_4 = 24 (`M_4_eq_24`), M_n ≤ 32·3^(n-4) for
  n = 5, ..., 8 (`upper_bound_small`) and M_n ≤ 4·3^(n-2) for n = 4, ..., 10
  (`upper_bound_cert`). The Python-verified ternary-strip systems through
  n = 18.
- M_5 = 96 under the relaxed-connectedness convention (`thm:m5rel`).
- The detector constructions and the per-record corpus verdicts, as facts
  about the stored records. Sink-kernel monotonicity. The catalog of failed
  approaches. The analysis of ARG's 1985 bound, as a statement about ARG's
  functional.
- M_4 ≥ 24 and M_5 ≥ 96 are confirmed in this release by complete SAT runs,
  which return UNSATISFIABLE on (2,2,2,2) and on all six classes of state
  vectors with product below 96 at n = 5. Rerun them with
  `python3 probes/satlab/verify_small_n_lower_bounds.py` (needs `kissat`).

Sink-kernel monotonicity implies that the sink kernel is empty on the good
cycles of the two new systems, and the verification script confirms it. The
n = 10 sweep of v1.0 covered all 291 multisets with product below 26244,
including {2^3, 3^6, 4}, and Axis C fired on every probe. A valid system
exists on that multiset; the sweep did not reach its good cycle. A detector
that fires on every tested probe gives no information about a multiset.

## Status for each n

| n | status in v1.1 |
|---|---|
| 3 | M_3 = 8. Exact, trivial. |
| 4 | M_4 = 24. Exact: Lean theorem `M_4_eq_24`; the lower bound is also confirmed by complete SAT. |
| 5 | M_5 = 96. Exact: Lean upper bound; lower bound by complete SAT on all six classes with product below 96. The Appendix C stream covers one class. |
| 6 | M_6 ≤ 288. Of the 22 classes with product below 288, 17 have a completed negative computation of mixed rigor and 5 have none: (2,2,2,2,2,6), (2,2,2,2,2,7), (2,2,2,2,3,5), (2,2,2,2,2,8), (2,2,2,2,4,4). |
| 7 | M_7 ≤ 864. No complete search was run. |
| 8 | M_8 ≤ 2592. No lower-bound search below 2592 was run. |
| 9 | M_9 ≤ 7776. No lower bound from this work. |
| 10 | M_10 ≤ 23328. No lower bound from this work. |

For every n ≥ 6 the only proved lower bound is the classical M_n > 2^n of the
1985 Stanford seminar.

## The revised conjectures

- **Upper bound.** For every n ≥ 5 a valid system with product 32·3^(n-4)
  exists on a state vector with multiset {2^3, 4, 3^(n-4)}. This is checked
  for n = 5, ..., 10: in `lean/` for n ≤ 8 and in `lean-counterexample/` for
  n = 9 and n = 10. The ternary-strip bound 4·3^(n-2) is weaker; it is the
  best explicit bound for 11 ≤ n ≤ 18, and for n ≥ 19 only 3^n is known.
- **Lower bound.** M_n ≥ 32·3^(n-4) is proved at n = 5 only. For n ≥ 6 it is a
  tentative conjecture, with partial evidence at n = 6 and n = 7 and none for
  n ≥ 8. M_9 could be smaller than 7776.
- If both hold, then M_n = 32·3^(n-4) for all n ≥ 5 and M_n^(1/n) tends to 3.
- The only ratio of consecutive values that is known is M_5/M_4 = 4.

## How the new systems were found

The systems come from a SAT encoding of validity, solved with kissat; an
independent verifier re-checks every model. The unseeded search timed out at
n = 9 after 20 h per orientation. A seeded search fixes the rule tables of the sites of sizes
(2,3,4) around the quaternary site of the n = 8 witness and solves for the
other sites; it returned the n = 9 system in 117 s. A five-site block from the
n = 9 system gave the n = 10 system in 442 s. Commands and raw results are in
`probes/satlab/`. A timeout or a seeded UNSATISFIABLE answer decides nothing
about a multiset.

## Material preserved from v1.0

Research logs, memos, probe scripts with their stored outputs, data files and
the Lean sources under `lean/` are preserved as released in v1.0. They may
state the retracted claims: M_9 = 8748, M_n ≥ 4·3^(n-2) for n ≥ 9, a phase
transition at n = 9, and exact values at n = 6, 7, 8. This covers
`exploration_logs/`, `docs/lean_docs/`, `docs/arg_lcm/`, `docs/axisc/`,
`docs/currency/`, `docs/m5rel/`, `docs/parity/`, the memos at the top level of
`docs/`, `probes/` (outside `probes/satlab/`), and the comments and open
statements in `lean/`. The labels printed by `docs/verify_witnesses.py`, such
as `M_6=288`, name the product of a stored system and are upper bounds.

Six reference documents were corrected in place and carry a dated note:
`docs/witness_primer.md`, `docs/witnesses.md`, `docs/witnesses.tex` (with its
PDF), `docs/parity/parity_runner_README.md`, and `README.md` and
`REJECTION_STREAM.md` under `probes/exhaustive_search/`.
