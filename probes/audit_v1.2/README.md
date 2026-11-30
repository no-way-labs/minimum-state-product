# Checks for v1.2

This directory holds the computations that were run for the v1.2 revision of
the paper, one subdirectory per part of the paper or of the companion note
`paper/detector_note.pdf`. Each subdirectory has its
own `README.md` with the full list of files, the result of each computation
and the tools of the recorded runs. Each `.out` file is the stored output of
the command named for it. Eight of them end with a line `exit status: 0` that
the shell appended when the output was stored and that the command does not
print: `verify_new_witnesses.out`, `verifier_main.out`,
`verify_all_witness_json.out`, `gray_two_cycles_n4.out`,
`verify_small_n_lower_bounds.out` and `verify_sol3v1_extended.out` in
`upper/`, and `one_privilege_counts.out` and `dijkstra_four_state.out` in
`models/`. This file says what each subdirectory checks and
gives its commands. Every command below starts at the repository root.

`python3` needs the standard library only. `python3.13` stands for an
interpreter with the packages of `requirements.txt` (numpy, scipy, z3-solver).
Some scripts need `kissat` or `cadical` on `PATH`; the subdirectory files say
which.

On 2026-11-30 the following commands of this file were run again and ended
with status 0: `gray_two_cycles_n4.py`, `clb_rerun.py 5 6`, `sweep_check.py`,
`check_corpus.py`, `currency_table.py`, `all_binary_lower_bound.py`,
`rule_family_counts.py`, `models_1985.py` and `local_algebra.py`. The other
commands were not run again on that date; for them, the scripts exist and the
recorded outputs are the `.out` files.

## upper

`upper/` checks the statements of the paper on the upper-bound systems and on
the Lean theorems. It records what the Mathlib development `lean/LeanMn`
proves (the definitions of `valid`, the statements and axioms of five
theorems, and a proof that `valid` holds for a system with a configuration
without a privileged processor), the comparison of the Lean rule tables with
the Python witnesses, the Python reruns of the systems for n = 4 to 16, the
two-cycle system on (2,2,2,2) of the 1985 notes, and the cost of two kernel
checks of `lean-counterexample/` under its earlier toolchain. The Lean
commands need the compiled library of `lean/` and are listed in
`upper/README.md`. The Python commands are:

```
python3 docs/verify_witnesses.py
python3 probes/satlab/verify_new_witnesses.py
python3 probes/strip_cycle_stats.py 4 12 --xcheck
python3 probes/audit_v1.2/upper/clb_rerun.py 5 14
python3.13 probes/clb_fast_generalize.py 15 16
python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py
```

## detectors

`detectors/` checks the section of the companion note on the two detectors (the
circulation detector C1 and the sink-kernel detector Axis C) and its
appendix. It recomputes both detectors on the 97 records of the corpus and
compares them with the stored verdicts, solves the linear program again,
regenerates candidate cycles, and reruns the searches over orderings at
n = 9. Its commands run inside the directory. `check_corpus.py` writes
`check_corpus.json` and `lp_certificates.json` again; on 2026-11-30 a rerun
left both files unchanged between two runs and printed the stored
`check_corpus.out`.

```
cd probes/audit_v1.2/detectors
python3.13 -B build_corpus_cycles.py > build_corpus_cycles.out
python3 -B check_corpus.py > check_corpus.out
python3.13 -B lp_resolve.py > lp_resolve.out
python3.13 -B regen_candidates.py > regen_candidates.out
python3.13 -B selection_rerun.py > selection_rerun.out
python3.13 -B n9_third_multiset.py > n9_third_multiset.out
python3.13 -B n9_orderings_rerun.py 2,2,2,3,3,3,3,3,4 > n9_orderings_rerun_2e3_3e5_4.out
python3.13 -B n9_orderings_rerun.py 2,2,2,2,3,3,3,3,6 > n9_orderings_rerun_2e4_3e4_6.out
python3 -B sweep_check.py > sweep_check.out
python3.13 -B sweep_sample_regen.py > sweep_sample_regen.out
python3.13 -B tsided_counterexamples.py > tsided_counterexamples.out
python3 -B cycles_up_to_symmetry.py > cycles_up_to_symmetry.out
```

The recorded times are between 1 second and 9 minutes for one command
(`detectors/README.md`).

## models

`models/` backs the comparison of the six properties of the paper with the
requirements of Dijkstra (1974) and the subsection on his three solutions.
`one_privilege_counts.py` counts, for the stored systems for n = 3 to 10, for
Dijkstra's K-state solution and for his three-state solution, the
configurations with exactly one privileged processor and the configurations of
the good cycle. `dijkstra_four_state.py` writes Dijkstra's four-state solution
as a ring system on (2, 4, ..., 4, 2) and tests properties (1) to (6) for
n = 3 to 6, with both choices of the move when a machine has two privileges.
Both scripts use the standard library only and take less than 10 s.

```
python3 probes/audit_v1.2/models/one_privilege_counts.py
python3 probes/audit_v1.2/models/dijkstra_four_state.py
python3 probes/audit_v1.2/models/subset_moves_sol3v1.py
```

## landscape

`landscape/` checks the numbers of the section on approaches that failed and
of its appendix, which are in the companion note, and of the subsection on
ARG's bound and of the related-work section of the paper. It recomputes the table of cycle-level quantities, reads numbers
from stored result files, solves the circulation linear program with and
without one class of edges, decides the all-binary vectors (2, ..., 2) with
the SAT encoding, and compares the bibliography with an online index.
`lp_restricted_check.py` needs numpy and scipy, `all_binary_lower_bound.py`
needs kissat, and `bib_check.py` needs network access (Crossref, DataCite,
HAL, arXiv).

```
python3 probes/audit_v1.2/landscape/currency_table.py
python3 probes/audit_v1.2/landscape/landscape_raw_check.py
python3.13 probes/audit_v1.2/landscape/lp_restricted_check.py
python3 probes/audit_v1.2/landscape/all_binary_lower_bound.py
python3 docs/arg_lcm/arg_lcm_finite_checks.py
python3 probes/probe_sk_smart_walk_2026-04-20.py
python3 probes/audit_v1.2/landscape/bib_check.py
```

## encoding

`encoding/` checks the SAT encoding of `probes/satlab/sat_valid_system.py`
against the appendix "The SAT encoding" and checks the lower-bound arguments
of the paper. It compares the encoding with a brute-force enumeration of all
2^24 rule families on (2,2,2), tests instances with every rule fixed, repeats
the seven lower-bound formulas with a second solver, builds an independent
CNF and a z3 encoding for the convention without connectedness, and runs the
searches on vectors with four consecutive binary entries. Solvers: kissat and
cadical. The longest recorded command takes 16 minutes.

```
cc -O2 -o n3_bruteforce probes/audit_v1.2/encoding/n3_bruteforce.c
python3 probes/audit_v1.2/encoding/encoding_tests.py n3 fixed
python3 probes/audit_v1.2/encoding/all_binary.py enum forced sat
python3 probes/audit_v1.2/encoding/small_n_solvers.py
python3 probes/audit_v1.2/encoding/relaxed_cnf.py
python3.13 probes/audit_v1.2/encoding/z3_relaxed.py
python3 probes/audit_v1.2/encoding/four_binaries.py n6 p96
python3 probes/audit_v1.2/encoding/four_binaries_structure.py
python3 probes/audit_v1.2/encoding/models_1985.py
python3 probes/audit_v1.2/encoding/rule_family_counts.py
```

The first line compiles the brute-force program only. Its run command, with
the output file names, is in `encoding/README.md`.

## four_binaries

`four_binaries/` checks the theorem on four cyclically consecutive binary
processors: for n ≥ 5, a state vector with four cyclically consecutive
entries 2 carries no set G with properties (1) to (5) under the central
daemon. The proof is in the paper and does not depend on these scripts. Both
scripts are exact and use the standard library only. `local_algebra.py`
simulates the traversals of a block of four binary processors, compares the
rule entries of the two inner processors with the tables of the proof, and
checks that, among the sets of traversal descriptors that contain both
phases, none with both directions is consistent. `end_to_end.py` enumerates, for a given state vector, every cycle
through 0^n whose rule entries are single-valued and on which every processor
moves, and checks the steps of the proof on each cycle. Its second argument is
a limit, described in `four_binaries/README.md`. With the word `control` it
runs on (4,2,2,2,3), which has three consecutive binary entries and is outside
the theorem.

```
D=probes/audit_v1.2/four_binaries
python3 $D/local_algebra.py
for v in 2,2,2,2,2 3,2,2,2,2 4,2,2,2,2 2,2,2,2,2,2 3,2,2,2,2,2 3,2,2,2,2,3; do
  python3 $D/end_to_end.py $v 500
done
python3 $D/end_to_end.py 5,2,2,2,2 240
python3 $D/end_to_end.py 4,2,2,2,3 300 control
python3 $D/count_classes.py
```

`count_classes.py` counts, for n = 5, ..., 8, the classes of state vectors
with product below 32·3^(n-4) under rotation and reflection and those with
four cyclically consecutive entries 2: 4 of 6, 11 of 22, 39 of 77 and 159 of
343.
