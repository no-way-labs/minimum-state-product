# Reviewer's map: each claim of the paper, its status, and how to check it

This file is the map for version 1.2 of the paper (`paper/main.pdf`). Each
row names a claim by its label in `paper/main.tex` and gives its status, a
command or a file that checks it, and the time of the check. Commands without
`cd` start at the root of the repository. `CORRECTION.md` lists what changed
from v1.1. In v1.2 the sections on the detectors and on the approaches that
failed moved to the companion note `paper/detector_note.pdf`; the rows of the
two sections below that are marked "companion note" name labels of
`paper/detector_note.tex`, and no result of the paper depends on them.

## Status words

The status words are those of the paper (beginning of `sec:main`).

- **proved**: the paper contains a complete proof. A command in such a row
  checks an instance of the statement or a step of the proof; the proof does
  not depend on it.
- **proved with computation**: the proof contains a finite computation in
  exact arithmetic that the stated command repeats.
- **kernel-checked**: a theorem of the Lean project `TokenRing`
  (`lean-counterexample/`, Lean 4.36.0, no Mathlib) states that some state
  vector of the given length and product carries a system that satisfies a
  predicate with all six properties, and the checks over the configurations
  are evaluated in the Lean kernel (`decide +kernel`). Axioms: `propext` and
  `Quot.sound`.
- **Python-verified**: a Python verifier, by enumeration of all configurations
  of the system, accepts it with a good set that is one directed cycle of
  configurations. Property (6) holds for such a set. The routine
  `verify_system` of `docs/verifier.py` tests properties (1) to (5) and does
  not test property (6) separately; the function `verify` of
  `docs/verify_witnesses.py` takes one cycle as the good set from the start
  (`sec:upper-verification`).
- **formalised in `LeanMn`, properties (2) to (6)**: a theorem of the Mathlib
  development `lean/LeanMn`. Its predicate `LeanMn.valid` has no liveness
  clause, two of its theorems do not fix the number of processors, and its
  finite checks use `native_decide` (`lean/KNOWN_ISSUES.md`).
- **evidence**: a computation on single candidate cycles; it supports no
  bound on M_n.
- **conjecture**, **open**: not proved.

## Times

"tested" means that the command was run for this file on 2026-11-30, on one
core of a laptop, and ended with exit code 0 in the stated time. "recorded"
means that the time is that of the stored run and the command was not run
again for this file.

## Setup

- Python 3.11 or newer. The standard library is enough unless a row names
  `kissat` (4.0.4), `cadical` (3.1.0) or the packages of `requirements.txt`
  (numpy, scipy, z3-solver); in the rows, `python3.13` stands for an
  interpreter with these packages.
- `TokenRing`: [elan](https://github.com/leanprover/elan); toolchain
  `leanprover/lean4:v4.36.0`; no dependency.
- `LeanMn`: `cd lean && lake exe cache get && lake build LeanMn` (toolchain
  v4.28.0, Mathlib v4.28.0). The target must be named: the package has no
  default target, and a bare `lake build` reports 0 jobs.

Kernel check of every upper bound:

```
cd lean-counterexample
lake build
```

Recorded: 27 commands (one per module, then the root module, in the order of
`lean-counterexample/CHECK_ON_LINUX.md`) on one core under Linux, 2312 s in
all; 474 s to 581 s for each of the three modules on ten processors, 142 s to
167 s for each of the three modules on nine processors, less than 49 s for
every other module. The log is in `lean-counterexample/linux_check_logs/`.

On the same machine the commands `lake check --paranoid` and
`lake comparator --paranoid` accept the project in six proof checkers, and
the second command finds each of the 23 statements of `comparator.json` in
the root module with no axiom other than `propext` and `Quot.sound`.

## Main theorem and main results (`sec:intro`, `sec:main`)

| claim (label) | status | how to check | time |
|---|---|---|---|
| `thm:main`: parts (a) to (d) | the conjunction of `thm:exact-values`, `thm:non-extension`, `thm:four-binaries` with `cor:lower-quarter` and, for the subset-move model, `rem:four-binaries-hypotheses`, and `thm:m5rel`. The exact values are values of M_n, the minimum in Dijkstra's setting (central daemon, legitimate states connected) with the three conventions of `sec:prelim-five` | the rows of these labels | |
| `rem:main-scope` (remark): the upper bounds of parts (a) and (b) hold for M_n and for M_n^rel and do not transfer to the subset-move model; for 5 ≤ n ≤ 13 the upper bound of the paper on M_n^sub is 2·3^(n-1), for n ≥ 14 it is the bound 3^n of the 1985 notes, and for n ≥ 6 the paper determines neither M_n^rel nor M_n^sub | proved for the two inclusions (`sec:prelim-model`); the systems behind M_4 ≤ 24 and M_n ≤ 32·3^(n-4) are not valid under subset moves (computation) | `python3 probes/audit_v1.2/encoding/models_1985.py` | tested, 1 s |
| `prop:sol3v1-subset`: the system on (2,3,...,3), a variant of Dijkstra's three-state solution with one two-state processor, is valid in the subset-move model for 3 ≤ n ≤ 13; hence M_n^sub ≤ 2·3^(n-1) for these n, and 96 ≤ M_5^sub ≤ 162 | proved with computation: enumeration of the graph of subset steps for each n; no proof for general n. Controls: Dijkstra's three-state system and the two-cycle system on (2,2,2,2) (valid), the systems on (2,2,2,3) and (2,2,2,3,4) (not valid). The run stops at n = 14, which did not finish within 180 s | `python3 probes/audit_v1.2/models/subset_moves_sol3v1.py`; stored output `probes/audit_v1.2/models/subset_moves_sol3v1.out` | tested on 2026-11-30, 5 min in all (57 s for n = 13) |
| `thm:exact-values`, n = 3: M_3 = 8 | lower bound: every m_i is at least 2. Upper bound: kernel-checked (`upper_bound_3`) | `cd lean-counterexample && lake build TokenRing.Small3`; `python3 docs/verifier.py` prints `n=3, Gray code: VALID` | Lean: recorded, under 49 s. Python: tested, 1 s |
| `thm:exact-values`, n = 4: M_4 = 24 | lower bound: proved (`prop:all-binary`); also formalised in `LeanMn` (`M_4_lower`) and a complete SAT search with a checked LRAT proof. Upper bound: kernel-checked (`upper_bound_4`) | `cd lean-counterexample && lake build TokenRing.Small4`; `python3 probes/satlab/verify_small_n_lower_bounds.py` (kissat) | Lean: recorded, under 49 s. SAT: tested, 62 s |
| `thm:exact-values`, n = 5: M_5 = 96 | proved with computation. Lower bound: `thm:four-binaries` excludes (2,2,2,2,m), m = 2, ..., 5; for (2,2,2,3,3) and (2,2,3,2,3) the LRAT proof of unsatisfiability is checked by the LRAT checker of the Lean 4 standard library. Upper bound: kernel-checked (`upper_bound_5`) | `python3 probes/satlab/verify_small_n_lower_bounds.py` (kissat; all seven vectors UNSATISFIABLE); certificates and their check records: `probes/certs/CERTIFICATES.md`; the directory holds the check records for the seven formulas and the proof files for six of them (the proofs for (2,2,2,2,5) are not in the repository); `python3 probes/certs/make_certs.py` regenerates and rechecks the proofs; `cd lean-counterexample && lake build TokenRing.Absorber5` | SAT: tested, 62 s. `make_certs.py`: not run for this file, see `probes/certs/README.md`. Lean: recorded, under 49 s |
| `thm:exact-values`, n = 6: M_6 = 288 | proved with computation. Lower bound: `thm:four-binaries` excludes 11 of the 22 classes; kissat returns UNSAT on the other 11; no proof of unsatisfiability was produced or checked; cadical 3.1.0 returns UNSAT on the same 11 classes, and its rows record the solver. The rows of the 11 kissat runs do not record the solver. The job script is not in the release. By its description in `probes/satlab/results/README.md` the job built kissat from the release tag `rel-4.0.4`; the first line of the stored output `probes/satlab/results/results_lb_n6_below_288.log` gives the path of the solver that the job built and shows that the job ran 32 solver processes in parallel, so that the solve times are times of single instances on a shared host. No stored output records the version of the solver. Upper bound: kernel-checked (`upper_bound_6`) | `python3 probes/satlab/verify_n6_lower_bound.py --list` (classification and stored rows; no solver); `python3 probes/satlab/verify_n6_lower_bound.py` (repeats the 11 runs; kissat; appends its rows to `probes/satlab/results/results_lb_n6_local.jsonl` and leaves the stored rows unchanged); rows: `probes/satlab/results/results_lb_n6_below_288.jsonl`, `results_lb_n6_cadical.jsonl`, `results_lb_n6_rerun.jsonl`; provenance: `probes/satlab/results/README.md`, `results_lb_n6_below_288.log`; `cd lean-counterexample && lake build TokenRing.Absorber6` | `--list`: tested, 1 s. Full run: recorded, 14418.2 s of solver time. Lean: recorded, under 49 s |
| `thm:non-extension`: M_n ≤ 32·3^(n-4), 5 ≤ n ≤ 10 | proved with computation (Python-verified) and kernel-checked (`upper_bound_5`, ..., `upper_bound_10`; for n = 9, 10 also `TokenRing.N9.n9_valid`, `TokenRing.N10.n10_valid`) | `python3 docs/verify_witnesses.py` (n = 5, ..., 8); `python3 probes/satlab/verify_new_witnesses.py` (n = 9, 10, two verifiers); `python3 probes/audit_v1.2/upper/verify_all_witness_json.py` (two verifiers on the 22 files of `witnesses/`; output stored beside it); `cd lean-counterexample && lake build TokenRing.UpperBounds` | Python: tested, 1 s and 4 s. Lean: recorded; the modules for n = 9 and n = 10 took 142 s and 474 s |
| `obs:ratio-crossover` (remark): M_4/M_3 = 3, M_5/M_4 = 4, M_6/M_5 = 3; 1 ≤ M_7/M_6 ≤ 3 | arithmetic from `thm:exact-values` and the bounds 288 ≤ M_7 ≤ 864 | none | |
| `conj:ub-allN`: a valid system with product 32·3^(n-4) exists for every n ≥ 5 | conjecture. It holds for 5 ≤ n ≤ 10 (`thm:non-extension`) and is open for n ≥ 11; no system with product 32·3^7 at n = 11 is known to this work | row of `thm:non-extension` | |
| `conj:lb-allN`: M_n ≥ 32·3^(n-4) for n ≥ 5 | conjecture (tentative). It holds at n = 5 and n = 6 (`thm:exact-values`) and is open for n ≥ 7; the proved lower bounds for n = 7, ..., 10 are 288, 576, 1728, 3456 | rows of `thm:exact-values` and `cor:lower-quarter` | |
| `cor:asymptotic`: 24^(1/4) ≤ liminf M_n^(1/n); if Dijkstra's three-state solution is valid for every n ≥ 3, as stated in the cited sources, then limsup M_n^(1/n) ≤ 3; further conditional statements under the two conjectures | the bound on liminf is proved, from `cor:lower-quarter`. The bound on limsup is conditional on the cited result M_n ≤ 3^n; the paper recomputes the validity of the three-state solution for 3 ≤ n ≤ 8 only | none | |
| `rem:problem4` (remark): liminf (M_n^sub)^(1/n) ≥ 24^(1/4) > 2 | proved, from `cor:lower-quarter` and M_n^sub ≥ M_n^rel; this answers the second question of Problem 4 positively. The paper states that a search of the literature after 1985 found no published proof of the remark of R. F. Crew in the notes or of the inequality liminf (M_n^sub)^(1/n) > 2 (`sec:intro-contrib`; record of the search: `docs/literature_search_v1.2.md`, dated 2026-11-30). The search found one lower bound on the number of configurations announced for a related model (V. Villain, Dagstuhl Seminar Report 220, 1998), of which the abstract only was obtained; `sec:related-post1985` says what it would imply. The question on limsup is open in each of the three models | `python3 probes/audit_v1.2/encoding/models_1985.py` (the stored systems under the central daemon and under subset moves) | tested, 1 s |
| `thm:m5rel`: M_5^rel = 96 | proved with computation. Four of the six classes below 96 are excluded by `thm:four-binaries`; on the other two, (2,2,2,3,3) and (2,2,3,2,3), the bound rests on UNSAT answers on two encodings of the relaxed model, a z3 formulation of properties (1) to (5) and a separate CNF, neither of which is the formula of `app:sat-encoding`; no proof file was checked for these answers. Both encodings return UNSAT on all six classes | `for ms in 2,2,2,2,2 2,2,2,2,3 2,2,2,2,4 2,2,2,3,3 2,2,3,2,3 2,2,2,2,5; do python3.13 docs/m5rel/smt_relaxed_n5_n6.py --ms "$ms" --sym-break --timeout 1800 --quiet; done`; control `python3.13 docs/m5rel/smt_relaxed_n5_n6.py --ms 2,2,2,3,4 --sym-break --verify --quiet`; CNF encoding `python3 probes/audit_v1.2/encoding/relaxed_cnf.py` (kissat) | first vector of the loop and the control: tested, 1 s each. Whole loop: recorded, 123.9 s (`probes/audit_v1.2/encoding/z3_relaxed.out`). CNF: recorded, see `probes/audit_v1.2/encoding/README.md` |

## Upper-bound systems (`sec:upper`)

| claim (label) | status | how to check | time |
|---|---|---|---|
| `thm:upper-bound-small`: for n = 5, ..., 8 some system with product 32·3^(n-4) satisfies `LeanMn.valid` | formalised in `LeanMn`, properties (2) to (6) (`upper_bound_small`); the statement does not fix the number of processors. The same four systems are kernel-checked (`upper_bound_5`, ..., `upper_bound_8`) | `cd lean && lake build LeanMn.UpperBound.Theorem`; `cd lean-counterexample && lake build TokenRing.Absorber5 TokenRing.Absorber6 TokenRing.Absorber7 TokenRing.Absorber8` | not run for this file |
| `thm:upper-bound-cert`: for n = 4, ..., 10 some system with product 4·3^(n-2) satisfies `LeanMn.valid` | formalised in `LeanMn`, properties (2) to (6) (`upper_bound_cert`); the statement does not fix the number of processors. The strip systems are kernel-checked for the same n (`strip_4`, ..., `strip_10`; `strip_clb_5`, ..., `strip_clb_10`) | `cd lean && lake build LeanMn.UpperBound.Theorem`; `cd lean-counterexample && lake build TokenRing.UpperBounds TokenRing.UpperBoundsClb` | Lean: recorded; the strip modules for n = 10 took 581 s and 571 s |
| `thm:M4-eq-24`: (i) some system on four processors with product 24 satisfies `LeanMn.valid`; (ii) no system on four processors with product below 24 satisfies it | formalised in `LeanMn` (`M_4_eq_24`, the conjunction of `M_4_upper` and `M_4_lower`). Statement (ii) gives M_4 ≥ 24; statement (i) is also kernel-checked (`upper_bound_4`) | `cd lean && lake build LeanMn.SmallN.Theorem`; statements and axioms: `probes/audit_v1.2/upper/leanmn_statements.out` | not run for this file |
| `sec:upper-clb`, `sec:upper-cup2`: ternary-strip systems on (2,3,...,3,2), good cycle of 3n - 2 configurations | kernel-checked for n = 4, ..., 10; Python-verified for n ≤ 16 (CUP-2 for 4 ≤ n ≤ 12, CLB for 5 ≤ n ≤ 16); for n = 17, 18 a log record only | `cd probes && python3 strip_cycle_stats.py 4 12 --xcheck`; `python3 probes/audit_v1.2/upper/clb_rerun.py 5 14`; `python3.13 probes/clb_fast_generalize.py 15 16`; outputs in `probes/audit_v1.2/upper/` | first command: tested, 17 s. `clb_rerun.py 5 6`: tested, 1 s. The others: recorded |
| `sec:upper-sol3v1`: M_n ≤ 2·3^(n-1) for 3 ≤ n ≤ 13 | Python-verified for these n; no proof for general n | `python3 probes/verify_sol3v1_extended.py`; output `probes/audit_v1.2/upper/verify_sol3v1_extended.out` | recorded |
| `tab:gray-historical`: (2,2,2,2) carries a system with two cycles of 8 good configurations, valid in the relaxed model and in the subset-move model, and not valid with the connectedness property | proved with computation (exact enumeration of the 272 rule tables with one privileged processor in every configuration, which tests the relaxed model and the connected model; the subset-move model is tested by the second command) | `python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py`; `python3 probes/audit_v1.2/encoding/models_1985.py` | tested, 1 s each |
| `app:lean-encoding-audit`: the rule tables of the `LeanMn` sources equal the Python tables | computation; the runner does not examine the predicate `LeanMn.valid` | `cd docs/parity && python3 parity_runner.py` (rewrites `parity_report.json`) | tested, 1 s |

## Lower bounds (`sec:lower`)

| claim (label) | status | how to check | time |
|---|---|---|---|
| `prop:all-binary`: for n ≥ 4 the all-binary state vector carries no valid system (n = 4 with property (6); n ≥ 5 without it); hence M_n ≥ 3·2^(n-1) | proved. Checks: an enumeration without a solver for n = 4, 5, 6, and UNSAT of the complete encoding for n = 4, ..., 10 | `python3 probes/audit_v1.2/encoding/all_binary.py enum`; `python3 probes/audit_v1.2/landscape/all_binary_lower_bound.py` (kissat) | tested, 9 s and 6 s |
| `lem:binary-movers`: movers at binary processors on a cycle of good configurations | proved | row of `thm:four-binaries` | |
| `thm:four-binaries`: for n ≥ 5 a state vector with four cyclically consecutive binary processors carries no set of good configurations with properties (1) to (5) | proved; the proof contains no computation. Two exact computations check its steps | `python3 probes/audit_v1.2/four_binaries/local_algebra.py`; `python3 probes/audit_v1.2/four_binaries/end_to_end.py 2,2,2,2,2 500` (also 3,2,2,2,2 and 2,2,2,2,2,2); the other vectors and the control: `probes/audit_v1.2/four_binaries/README.md` | `local_algebra.py`: tested, 2 s. The three `end_to_end.py` runs: tested, 1 s each. The others: recorded |
| `cor:lower-quarter`: M_n ≥ M_n^rel ≥ 2^(n-⌈n/4⌉)·3^(⌈n/4⌉) ≥ 24^(n/4) for n ≥ 5 | proved, from `thm:four-binaries` by counting | none | |
| `rem:four-binaries-hypotheses` (remark): the bound holds for M_n^sub; four cannot be replaced by three, and n ≥ 5 cannot be replaced by n ≥ 4 | proved, from the inclusion of the models; the two examples are the system on (2,2,2,3,4) and the two-cycle system on (2,2,2,2) | `python3 docs/verify_witnesses.py`; `python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py` | tested, 1 s each |
| `sec:lower-exhaustive`: M_4 ≥ 24 and M_5 ≥ 96 by complete SAT searches on the classes below the bound; stored rejection results of the procedure of `app:exhaust` for three inputs | see the rows n = 4 and n = 5 of `thm:exact-values`. The procedure of `app:exhaust` was run on n = 3, (2,2,2,2) and (2,2,2,2,2) only, and no lower bound rests on it | `python3 probes/exhaustive_search/driver.py --summary-only` (its lines for n = 7, 8 and 9 are labelled as reference products and not as values of M_n); `python3 probes/exhaustive_search/driver.py --replay artifacts/rejections/`. Do not run `driver.py` without a flag: that starts the full search and overwrites `artifacts/rejections/` | tested, 2 s and 3 s |
| `sec:lower-n6`: M_6 ≥ 288 | see the row n = 6 of `thm:exact-values` | | |
| `sec:lower-arg`, `rem:arg-not-wrong`: the statement of A. R. Gangolli in the 1985 notes (p. 79), its hypotheses, and the values of the functional L on the orderings of {2^3, 4, 3^(n-4)} at n = 8, 9 | the statement is recorded in the notes without proof; no system of the paper satisfies its hypotheses (an even number of pairwise non-adjacent binary processors), and no result of the paper depends on it. The values of L are a computation | `cd docs/arg_lcm && python3 arg_lcm_finite_checks.py`. The file `docs/arg_lcm/paper.md` is a v1.0 text, preserved unedited; it states retracted claims | tested, 1 s |
| `sec:lower-no-extend`: for n ≥ 7 the lower bounds are those of `cor:lower-quarter` | no complete search exists for n ≥ 7; the bound M_7 ≥ 576 of the research log is not established | none | |

## SAT encoding (`app:sat-encoding`)

| claim (label) | status | how to check | time |
|---|---|---|---|
| `prop:graph-criterion`: a system is valid if and only if its configuration graph has no sink and exactly one directed cycle, on which every processor moves | proved. Check: all 2^24 rule families on (2,2,2) | `cc -O2 -o n3_bruteforce probes/audit_v1.2/encoding/n3_bruteforce.c`, then the run command of `probes/audit_v1.2/encoding/README.md`; output `n3_bruteforce.out` | recorded |
| `prop:cnf`: every model of the formula is a valid system; at full rank width the formula is satisfiable if and only if the state vector carries a valid system | proved. Tests of the program `build_cnf` against the formula are evidence about the program | `python3 probes/audit_v1.2/encoding/encoding_tests.py n3 fixed` (kissat, cadical); `python3 probes/certs/crossval.py controls` (rewrites `probes/certs/results/controls.json`) | `crossval.py controls`: tested, 63 s. `encoding_tests.py`: recorded |
| `prop:relaxed-criterion`: criterion without property (6) | proved. Check: the same enumeration on (2,2,2) | as for `prop:graph-criterion` | recorded |
| `app:sat-encoding-status`: status of each solver answer | see the rows of `thm:exact-values` and `thm:m5rel`; certificates in `probes/certs/` | `probes/certs/CERTIFICATES.md`, `probes/certs/SHA256SUMS` | |
| `lem:state-label-bijection`: renamings of states, rotations and the reflection preserve each of the six properties | proved | `docs/state_label_renaming_proof.md` (a v1.0 memo for the renaming case) | |
| `lem:quasi-uni` (remark): the statement on four cyclically consecutive binary processors for n = 3, n = 4 and n ≥ 5 | false at n = 3; part (i) of `prop:all-binary` at n = 4; `thm:four-binaries` for n ≥ 5 | `python3 probes/audit_v1.2/encoding/four_binaries.py n6` (kissat, cadical): UNSAT on three vectors at n = 6, independently of the proof | recorded |

## Companion note: detectors (`sec:detector`) and the open questions on them (`sec:note-open`)

Every statement of these sections concerns single candidate cycles. The
status of each verdict is evidence, and no bound on M_n rests on it.

| claim (label) | status | how to check | time |
|---|---|---|---|
| `def:lifted`, `lem:lift-projection`: a feasible circulation LP implies that Axis C fires; either verdict shows that the cycle is the good cycle of no valid system | proved. The definition is the rule of the code that produced the stored verdicts | row of `sec:detector-corpus` | |
| `sec:detector-corpus`: on the 97 records, C1 is LP-feasible on 83 of the 87 candidate records and LP-infeasible on the 4 others and on the 10 valid-system records; Axis C fires on the 87 and is silent on the 10 | evidence. The 87 candidate records carry 54 distinct sequences of configurations; both detectors are silent on every valid system by construction | `cd probes/audit_v1.2/detectors && python3 check_corpus.py` (rewrites `check_corpus.json` and `lp_certificates.json` with the same content); `cd docs/topo_revival && python3 farkas_verify.py farkas_certificates.json` | tested, 1 s each |
| `sec:detector-axis-c`, sweeps at n = 10, 11: Axis C fires on 320 and 585 probes | evidence about the probes; 214 and 473 of them are cycles of length 2n with two states per processor. The sweeps support no lower bound | `cd probes/audit_v1.2/detectors && python3 sweep_check.py`; one SMT cycle search: `cd docs/axisc && python3.13 probe_cycle_smt.py --ms 2,2,2,2,2 --L-max 10` | tested, 1 s each |
| `prop:hoffman`: the LP of the circulation detector is feasible if and only if the lifted-defect graph contains a directed cycle | proved | none | |
| `conj:tsided` (a proposition; the label is that of the conjecture of v1.1, which it refutes): for n = 6 and for n = 7 there is a candidate good cycle on a state vector with product below 32·3^(n-4) whose lifted-defect graph contains no directed cycle | proved with computation, on two explicit cycles; the stored file holds 19 such cycles. The statement of v1.1 (a directed cycle in the T+sided subgraph for every such cycle at 5 ≤ n ≤ 8) is false at n = 6 and n = 7; at n = 5 and n = 8 the note has neither a proof nor a counterexample. The sink kernel is nonempty on each of the 19 cycles, and the proposition has no consequence for M_n | `cd probes/audit_v1.2/detectors && python3.13 tsided_counterexamples.py` (rewrites `tsided_counterexamples.json`); stored output `tsided_counterexamples.out` | recorded, 2.5 minutes |
| `rem:detector-status` (remark): an LP-feasible verdict certifies that the cycle has no valid completion; an LP-infeasible verdict certifies nothing; the Lean declaration `peelTube_nonempty_small_n`, a `sorry`, is false as stated | proved for the first statement; the refutation of the Lean declaration compares the computation with the Lean definitions as read in the sources, and no Lean check of it was run (`lean/KNOWN_ISSUES.md`, point 9) | row of `conj:tsided` | |
| `app:lndsc-topo`, item 5 (no label of its own): for candidate good cycles on a state vector without two cyclically consecutive entries 3, the circulation LP has a feasible flow on transport and sided edges alone | false as a statement on all candidate good cycles: five of the 19 stored cycles, all at n = 7 and among them the cycle on (3,2,2,3,4,2,2), lie in the class and have acyclic lifted-defect graphs; v1.1 kept the statement as a conjecture. It agrees with the LP on the 74 candidate records of the corpus in the class | `probes/audit_v1.2/detectors/tsided_counterexamples.out`; `python3.13 probes/audit_v1.2/landscape/lp_restricted_check.py` | recorded |
| `conj:axis-c`: for 5 ≤ n ≤ 8, Axis C fires on every sub-threshold candidate cycle | conjecture. Evidence: 78 corpus records at these n. The form for n ≥ 9 is false: the sink kernel is empty on the good cycles of the systems at n = 9 and n = 10 | `python3 probes/satlab/verify_new_witnesses.py` (checks the empty sink kernels) | tested, 4 s |

## Companion note: approaches that failed (`sec:landscape`)

| claim (label) | status | how to check | time |
|---|---|---|---|
| `obs:locus` (remark): a reading of the five failures; no function of the multiset alone separates the n = 9 records | interpretation of the tests of the section; it has no command of its own. The numbers of the section are read from stored result files | `python3 probes/audit_v1.2/landscape/landscape_raw_check.py` | tested, 1 s |
| `obs:currency-null` (remark), `tab:currency-reframe`: on the 97 cycles none of the six cycle-level quantities has a higher AUC or strict-n count than the state product, which separates the classes by construction of the corpus; at n = 9 the strip record lies below all nine candidate records on five quantities and inside their range on H_pos sum | evidence (a recomputation of the table from the 97 cached cycles) | `python3 probes/audit_v1.2/landscape/currency_table.py` | tested, 1 s |

## Statements that no longer exist

The following entries of the v1.1 map have no counterpart in the paper.

- "The only known ratio is M_5/M_4 = 4" (`obs:ratio-crossover`): replaced by
  the three ratios of the row above.
- "For every n ≥ 6 the only proved lower bound is M_n > 2^n of the 1985
  seminar": replaced by `prop:all-binary` and `cor:lower-quarter`.
- "`lem:quasi-uni`: quasi-unidirectionality, an optimization of the search
  that the verifier confirms": the label is now on a remark, and the
  statement for n ≥ 5 is `thm:four-binaries`. The driver of `app:exhaust`
  records a flag for such vectors and does not prune on it.
- "`obs:currency-null`: the circulation LP null-separates the witnesses":
  the remark concerns the cycle-level quantities of `tab:currency-reframe`,
  and the command of v1.1 (`longest_ter_run_restricted_check.py`) needs an
  input file that is not in the repository.
- "`thm:m5rel`, SMT-certified": the status is proved with computation,
  without a checked proof of unsatisfiability.
- The identifier `IsValid`: the predicate of `LeanMn` is `LeanMn.valid`.
- "`conj:tsided`, conjecture": the statement is false at n = 6 and n = 7,
  and the label is now on the proposition of the companion note that states
  this.
- The restricted-class statement of the appendix on tests of topological
  invariants, kept as a conjecture in v1.1: it is false as a statement on all
  candidate good cycles (`app:lndsc-topo` of the companion note, item 5).
- "Not valid in Dijkstra's model", "Dijkstra's definition": the paper speaks
  of Dijkstra's setting (central daemon, legitimate states connected) and
  lists in `sec:prelim-five` the three points in which its definition
  differs from Dijkstra's text.

## Troubleshooting

* **`lake build` in `lean/` reports 0 jobs.** The package has no default
  target. Name the target: `lake build LeanMn`.

* **`lake build LeanMn.Research` emits `declaration uses sorry` warnings.**
  The research tree has 5 of them, listed in `README.md` under "The research
  tree". `lake build LeanMn` emits none. No claim of the paper uses the
  research tree. Two of the five stand for statements that are false
  (`lean/KNOWN_ISSUES.md`, point 9).

* **`driver.py` runs for a long time or rewrites `artifacts/rejections/`.**
  It was started without a flag, which launches the full search. Stop it,
  restore the directory with `git checkout -- artifacts/rejections`, and
  use `--summary-only` or `--replay PATH`.

* **A SAT script exits with status 2 or reports a missing solver.** `kissat`
  or `cadical` is not on `PATH`. Install kissat 4.x and cadical 3.x and run
  the script again.

* **A script reports that no temporary directory is usable.** The SAT
  scripts write their formulas to the temporary directory of the system; set
  `TMPDIR` to a writable directory.

* **`exact_check.py --self-test` fails.** The script needs the standard
  library only; confirm `python3 --version` is 3.11 or newer. The
  self-test runs the checker on two synthetic graphs. It is not a check
  of a corpus verdict; those are checked by
  `probes/audit_v1.2/detectors/check_corpus.py`.

* **Any `*.py` reports `ImportError: verifier`.** Python scripts under
  `probes/` assume `probes/` is on `sys.path`; scripts under `docs/`
  that depend on the verifier either `sys.path.insert` to `probes/`
  themselves or ship a local copy. Running from the repo root should
  work; if not, set `PYTHONPATH=probes:$PYTHONPATH`.

---

## Contact

Keston Aquino-Michaels, <kestonamichaels@gmail.com>.

Issues reproducing any row of this table are the single best form of
referee feedback. Please open a GitHub issue (or email directly)
quoting the command you ran, the expected output per this file, and
the actual output.
