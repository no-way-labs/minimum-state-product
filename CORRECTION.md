# Correction record

This file records the corrections to the paper "Minimum State Products on
Dijkstra's Token Ring: Exact Values for n ≤ 6 and the Bounds
24^(n/4) ≤ M_n ≤ 32·3^(n-4) for 5 ≤ n ≤ 10" (`paper/main.pdf`; versions 1.0
and 1.1 had the title "Minimum State Products on Dijkstra's Token Ring:
Small-n Values and the Upper Bound 32·3^(n-4) through n = 10") and to this
repository. Version 1.0 was corrected
by version 1.1 (2026-11-29), and versions 1.0 and 1.1 are corrected by
version 1.2. The section "Version 1.2" comes first. The section "Version 1.1"
holds the text of the correction notice of v1.1; where v1.2 supersedes or
corrects one of its sentences, a note in italics says so at that place.

M_n is the least product of the state counts over the valid systems on a ring
of n processors in the setting of Dijkstra (1974): a central daemon, and a set
of good configurations, taken as part of the system, with six properties
(liveness, mutual exclusion, closure, convergence, fairness, connectedness).
The paper lists the three points in which this definition differs from
Dijkstra's text (`sec:prelim-five`; item (d) below). Labels such as `thm:main` are
labels of `paper/main.tex`; the labels of the detector sections, of the
section on approaches that failed and of their appendices are labels of the
companion note `paper/detector_note.tex` (item (f) below).

## Version 1.2

### (a) The relation to Knuth's 1985 problem was misstated

Versions 1.0 and 1.1 presented M_n as the quantity of Problem 4 of the 1985
problem seminar of Knuth (Haddad and Knuth, report STAN-CS-85-1055,
pp. 67-79). They also called the central daemon without the connectedness
property "the convention of the 1985 seminar". Both statements are wrong. The
paper now defines three models (`sec:prelim-model`).

| model | daemon | properties | minimum |
|---|---|---|---|
| the model of the paper (Dijkstra's setting: central daemon, legitimate states connected) | central: one privileged processor moves | (1) to (6) | M_n |
| relaxed model (auxiliary model of the paper) | central | (1) to (5), no connectedness | M_n^rel |
| subset-move model (Problem 4 of the 1985 notes, p. 67) | any nonempty subset of the privileged processors moves in one step | (1) to (5), no connectedness (p. 70) | M_n^sub |

The quantity that the 1985 notes denote by M_n (p. 68) is M_n^sub, and the
two questions of Problem 4 (whether limsup M_n^(1/n) < 3, and whether
liminf M_n^(1/n) > 2) concern M_n^sub.

A system that is valid in the model of the paper is valid in the relaxed model, and
a system that is valid in the subset-move model is valid in the relaxed model
with the same good configurations. Hence M_n^rel ≤ M_n and
M_n^rel ≤ M_n^sub. Neither of the two outer models contains the other. The
system on (2,2,2,3,4) is valid in the model of the paper and not under subset
moves: the simultaneous move of P_2 and P_3 leads from 01001 to 01111 and
back. The system on (2,2,2,2) with two cycles of 8 good configurations is
valid under subset moves and in the relaxed model, and no system on (2,2,2,2)
is valid in the model of the paper. At n = 4 the three values are
M_4^sub = M_4^rel = 16 < 24 = M_4. Check:
`python3 probes/audit_v1.2/encoding/models_1985.py`.

Which results hold where:

| result | where it holds |
|---|---|
| exact values M_3 = 8, M_4 = 24, M_5 = 96, M_6 = 288 (`thm:exact-values`) | the model of the paper: they are values of M_n |
| upper bounds M_3 ≤ 8, M_4 ≤ 24 and M_n ≤ 32·3^(n-4), 5 ≤ n ≤ 10 (`thm:exact-values`, `thm:non-extension`) | the model of the paper and, by the inclusion of the models, the relaxed model. They do not transfer to the subset-move model: the systems behind M_4 ≤ 24 and M_n ≤ 32·3^(n-4) are not valid under subset moves |
| upper bound M_n^sub ≤ 2·3^(n-1), 3 ≤ n ≤ 13 (`prop:sol3v1-subset`) | the subset-move model: the system on (2,3,...,3), a variant of Dijkstra's three-state solution with one two-state processor, is valid under subset moves for these n (enumeration for each n, no proof for general n). It gives 96 ≤ M_5^sub ≤ 162. For n ≥ 14 the upper bound on M_n^sub is the bound 3^n that the 1985 notes state |
| no valid system with four cyclically consecutive binary processors, n ≥ 5 (`thm:four-binaries`) | the three models |
| lower bound 2^(n-⌈n/4⌉)·3^(⌈n/4⌉), n ≥ 5 (`cor:lower-quarter`) | the three models |
| M_5^rel = 96 (`thm:m5rel`) | the relaxed model; it gives M_5^sub ≥ 96, where the 1985 notes prove M_5^sub > 32 |

The paper gives no value of M_n^rel or M_n^sub for n ≥ 6. The lower bound of `cor:lower-quarter` gives liminf (M_n^sub)^(1/n) ≥ 24^(1/4)
> 2, which answers the second question of Problem 4 positively. A search of the literature after 1985
(`docs/literature_search_v1.2.md`, dated 2026-11-30) found no published proof
of the remark of R. F. Crew in the notes (item (c)) or of this inequality. The search found one lower bound on the number of
configurations announced for a related model (V. Villain, Dagstuhl Seminar
Report 220, 1998), of which we obtained the abstract only; if it holds in the
model of the notes, it implies this inequality as well (section Related work
of the paper). The question on the upper limit is open in each of the three
models. At n = 6 the proved bounds on the relaxed minimum are
144 ≤ M_6^rel ≤ M_6 = 288.

### (b) The Lean statements of v1.0 and v1.1

Versions 1.0 and 1.1 said that the Lean theorems `M_4_eq_24`,
`upper_bound_small` and `upper_bound_cert` of the Mathlib development
`lean/LeanMn` prove M_4 = 24, M_n ≤ 32·3^(n-4) for n = 5, ..., 8 and
M_n ≤ 4·3^(n-2) for n = 4, ..., 10. They called the predicate `IsValid` and
described it as an encoding of the six properties. These statements said more
than the theorems do.

1. No identifier `IsValid` exists. The predicate is `LeanMn.valid`
   (`lean/LeanMn/Dijkstra.lean`). It states properties (2) to (6): the system
   has a good cycle, and the relation of moves between configurations off the
   cycle is well founded. It has no liveness clause, that is, it does not
   state property (1). The file
   `probes/audit_v1.2/upper/valid_without_liveness.lean` proves that a system
   on four processors with product 24 satisfies `valid` and has a
   configuration without a privileged processor.
2. `upper_bound_small` and `upper_bound_cert` are existence statements about
   the state product. They do not fix the number of processors. `M_4_upper`
   and `M_4_lower` fix it at four.
3. M_n is not defined in Lean. The finite checks use `native_decide`, and the
   theorems depend on the axioms `propext`, `Classical.choice`,
   `Lean.ofReduceBool`, `Lean.trustCompiler` and `Quot.sound`.

The bounds stand, and v1.2 replaces their formal support. The self-contained
Lean project `lean-counterexample/` (library `TokenRing`, Lean 4.36.0, no
Mathlib, no dependency) has a predicate `IsValidSelfStabilizingSystem` with a
liveness conjunct. Each of its upper-bound theorems states that some
state-count vector of length n with product P carries a system that satisfies
the predicate, with n and P as numerals in the statement. The checks over the
configurations run in the Lean kernel (`decide +kernel`), and the theorems
depend on the axioms `propext` and `Quot.sound` only. The theorems are:

- `upper_bound_3`, ..., `upper_bound_10`: products 8, 24, 96, 288, 864, 2592,
  7776, 23328 at n = 3, ..., 10;
- `strip_4`, ..., `strip_10` (CUP-2 systems) and `strip_clb_5`, ...,
  `strip_clb_10` (CLB systems): product 4·3^(n-2) on (2,3,...,3,2).

In v1.1 this project held the systems at n = 9 and n = 10 only, on Lean
4.28.0. The equivalence of its predicate with the six properties is an
argument on the finite configuration graph and is not formalised.

The development `lean/LeanMn` is now secondary. Its theorems state properties
(2) to (6) for the systems with 4 ≤ n ≤ 8 and for the ternary-strip systems
with 4 ≤ n ≤ 10. Its theorem `M_4_lower` (no system on four processors with product
below 24 satisfies `valid`) is not affected by the missing liveness clause,
because every valid system satisfies `valid`; it has no counterpart in
`TokenRing`. The file `lean/KNOWN_ISSUES.md` lists the limits of this
development and the comments in its sources that are wrong. Its build command
is `lake build LeanMn`: the package has no default target, and the bare
`lake build` that the README of v1.1 gave builds nothing.

On Linux with Lean 4.36.0, the commands `lake check --paranoid` and
`lake comparator --paranoid` accept the project `TokenRing` in six proof
checkers, and the second command finds each of the 23 statements of
`lean-counterexample/comparator.json` in the root module with no axiom other
than `propext` and `Quot.sound`. The directory
`lean-counterexample/linux_check_logs/` holds the build log and the outputs of
these two commands.

### (c) The attribution of the lower bounds

**All-binary rings.** Versions 1.0 and 1.1 said that for n ≥ 6 the only
proved lower bound was "the classical M_n > 2^n of the 1985 Stanford
seminar". The 1985 notes assert, for the subset-move model, that the minimum
exceeds 2^n for n > 4 (p. 68, without proof), and they prove the case n = 5
(pp. 74-75). The published result is Proposition 2.1 of Tchuente (1981,
p. 53, proof on p. 54): a ring of two-state machines admits a
self-stabilizing mutual-exclusion algorithm if and only if it has at most
four machines. Tchuente's model allows the activation of any nonempty subset
of the privileged machines and does not require the legitimate configurations
to be reachable from one another. By our reading of his proof on p. 54, it
uses activations of single machines only; the proof of `prop:all-binary` in
the paper does not depend on this reading. The paper now proves the statement for the central daemon
(`prop:all-binary`): for n ≥ 4 the all-binary state vector carries no valid
system, and hence M_n ≥ 3·2^(n-1). For n ≥ 5 this is a special case of
`thm:four-binaries`.

**Four binary processors in a row.** After their proof for five binary
processors, the 1985 notes record a remark of RFC (Roger F. Crew in the list
of participants), who "said that with a slight variation, you could show that
any larger circuit can't have four 2-state processors in a row" (p. 75). The
notes record no proof, and their model is the subset-move model.
`thm:four-binaries` proves the statement for n ≥ 5 under the central daemon
with properties (1) to (5), which implies it for the model of the notes.
Versions 1.0 and 1.1 stated it as a lemma that "holds" (`lem:quasi-uni`),
without a proof, called it "quasi-unidirectionality" and attributed it to the
seminar; as stated there it is false at n = 3, where (2,2,2) carries valid
systems.

**ARG.** Versions 1.0 and 1.1 called ARG "the unsigned handle" of the notes
and cited "§2-§3" of the report for "ARG's LCM bound". ARG is Anil R.
Gangolli (list of participants, p. 5), who worked with DEA and AAM, and the
statement is on p. 79: "in any valid scheme allowing 2N non-adjacent 2-state
processors, the least common multiple, L, of the numbers of states in each of
the blocks intervening between the 2-state processors must be at least
N + 1." Its hypotheses are an even number 2N of binary processors, no two of
them adjacent, in the subset-move model. The notes give one sentence of
justification and no proof, and they record on p. 77 a remark of JFW that
"someone had discovered a bug in what ARG had done". The quasi-unidirectional
property of good cycles is a second statement of ARG on p. 79; it says
nothing about four processors in a row.

Two claims of v1.1 about this statement are withdrawn: that it "reproves
all-binary impossibility" (in an all-binary ring every binary processor has a
binary neighbour, and the hypothesis fails), and that "within its stated
non-adjacency hypothesis ARG's result is correct" (no proof is recorded). The
phrase "the non-adjacent orientations that ARG does cover" was also wrong:
the multiset {2^3, 4, 3^(n-4)} has three binary processors, an odd number,
and the statement applies to no ordering of it. No system of the paper
satisfies the hypotheses, and no result of the paper depends on the
statement. The evaluation of the functional L on the orderings of
{2^3, 4, 3^(n-4)} at n = 8 and n = 9 is retained (`sec:lower-arg`;
`cd docs/arg_lcm && python3 arg_lcm_finite_checks.py`).

### (d) Corrected factual statements

Each row gives a statement of v1.1, the statement of v1.2 that replaces it,
and the script or file of this repository that supports the replacement.
Paths under `probes/audit_v1.2/` are abbreviated to `audit:`.

**Upper-bound section and Lean appendix**

| statement in v1.1 | statement in v1.2 | evidence |
|---|---|---|
| The Lean predicate is `IsValid` and encodes the six properties. | The predicate is `LeanMn.valid`; it states properties (2) to (6) and has no liveness clause. | `audit:upper/valid_without_liveness.lean`, `audit:upper/leanmn_statements.out`, `lean/KNOWN_ISSUES.md` |
| `upper_bound_small` and `upper_bound_cert` prove M_n ≤ 32·3^(n-4) (n = 5, ..., 8) and M_n ≤ 4·3^(n-2) (n = 4, ..., 10). | The two theorems state the state product only and do not fix the number of processors. The bounds are stated with all six properties and the number of processors by `upper_bound_n`, `strip_n` and `strip_clb_n` of `TokenRing`. | `audit:upper/leanmn_statements.out`, `lean-counterexample/TokenRing/UpperBounds.lean`, `UpperBoundsClb.lean` |
| The kernel-checked project holds the systems at n = 9 and n = 10 (Lean 4.28.0; 95 s and 318 s on a laptop). | The project holds 22 systems: n = 3, ..., 10 at the products of the upper bounds, (2,2,2,4), and the strip systems for n ≤ 10 (Lean 4.36.0). The recorded build ran 27 commands on one core in 2312 s. | `lean-counterexample/README.md`, `lean-counterexample/linux_check_logs/` |
| A good cycle on (2,2,2,2) must pass through all 16 configurations, which gives M_4 ≥ 24. | Every cycle of good configurations on an all-binary ring has 2n configurations. M_4 ≥ 24 is proved (`prop:all-binary`); the proof of `M_4_lower` is described by its cases. | `audit:encoding/all_binary.py`, `artifacts/rejections/n4/ms-16-2-2-2-2.jsonl` |
| The parity runner prints hashes with the prefixes 7c5d, a8a2, 6651, 163d, a8a2, 6e4b and makes 12 mutants. | The hashes of the six rule tables are `327e02da2ef38197`, `52e6bcde3087ebbb`, `c2e016e7e65a2dc2`, `b46e849d6696e5b0`, `f53ed018fed78c78`, `df172be200cc7dee`. The runner makes one mutant per system, six in all. It does not examine the Lean predicate. | `audit:upper/parity_runner.out`; `cd docs/parity && python3 parity_runner.py` |
| One command reruns the parity check. | In the layout of v1.1 the command stopped with `ModuleNotFoundError: No module named 'verifier'`. The paths of the script are corrected, and the command runs. | `docs/parity/parity_runner.py` |
| In the SAT encoding the rank decreases along moves between bad configurations. | The rank decreases along every move whose result is not the base configuration 0^n, including the moves of the good cycle. | `probes/satlab/sat_valid_system.py`, `probes/satlab/README.md` |
| The ternary-strip systems are Python-verified through n = 18. | The CLB systems were rebuilt and checked for n = 5, ..., 16. For n = 17 and n = 18 the only record is a table in a log; the runs were not repeated. No CLB system is stored as data, and the script for n ≥ 15 runs its own checks. | `audit:upper/clb_rerun_5_14.out`, `audit:upper/clb_fast_generalize_15_16.out`, `exploration_logs/exploration_log_clb.md` |
| The family (2,3,...,3) gives M_n ≤ 2·3^(n-1) for all n ≥ 3. | The family is verified for n = 3, ..., 13. There is no proof for general n. | `probes/verify_sol3v1_extended.py`, `audit:upper/verify_sol3v1_extended.out` |
| The 1985 notes give the two-cycle system on (2,2,2,2) on p. 70; the system was not stored. | The notes give one of its two cycles on p. 71. The system is stored: 8 of the 272 rule tables on (2,2,2,2) with one privileged processor in every configuration consist of two cycles of 8 configurations. | `audit:upper/gray_two_cycles_n4.py`, `gray_two_cycles_n4.json` |
| The soundness theorem of the sink kernel is in a namespace `SinkKernel`. | The theorem is `LeanMn.SK.not_converges_of_SK_nonempty`. | `lean/LeanMn/LowerBound/SK/SinkKernel.lean` |
| `cd lean && lake build` builds the formalization. | The package has no default target, and the bare command builds nothing. The command is `lake build LeanMn`. | `lean/lakefile.lean` |

**Lower-bound section, main results and SAT encoding**

| statement in v1.1 | statement in v1.2 | evidence |
|---|---|---|
| For n ≥ 6 the only proved lower bound is M_n > 2^n of the 1985 seminar. | M_n ≥ 3·2^(n-1) for n ≥ 4 (`prop:all-binary`), and M_n ≥ 2^(n-⌈n/4⌉)·3^(⌈n/4⌉) for n ≥ 5 (`cor:lower-quarter`); attribution as in (c). | proofs in the paper; `audit:encoding/all_binary.out`, `audit:four_binaries/` |
| `lem:quasi-uni`: no valid system has four cyclically consecutive binary processors (stated without proof). | False at n = 3. At n = 4 it is part (i) of `prop:all-binary`. For n ≥ 5 it is `thm:four-binaries`, with a proof. | `audit:four_binaries/local_algebra.py`, `end_to_end.py` |
| M_6 ≤ 288 only; of the 22 classes below 288, 17 have a negative computation of mixed rigor and 5 have none. | M_6 = 288, proved with computation: 11 classes are excluded by `thm:four-binaries` and 11 by UNSAT answers of kissat and of cadical 3.1.0 at full rank width, without a proof of unsatisfiability; the kissat rows do not record the solver (see the table on the second audit below). | `python3 probes/satlab/verify_n6_lower_bound.py --list`, `probes/satlab/results/results_lb_n6_below_288.jsonl` |
| M_5 ≥ 96 rests on seven UNSAT answers of kissat. | Four of the six classes at n = 5 are excluded by `thm:four-binaries`. For the other two, the LRAT proof of cadical is accepted by the LRAT checker of the Lean 4 standard library. | `probes/certs/` (`CERTIFICATES.md`, `make_certs.py`) |
| The SAT encoding is "complete" (no proof given). | `prop:cnf`: every model is a valid system, and at full rank width the formula is satisfiable if and only if the state vector carries a valid system. | proof in the paper (`app:sat-encoding`); `audit:encoding/encoding_tests.py`, `n3_bruteforce.c` |
| The relaxed convention is the convention of the 1985 seminar, and Knuth's questions were posed under it. | See (a). The seminar's model has subset moves; the questions concern M_n^sub. | `audit:encoding/models_1985.py` |
| Enumeration of rule tables needs 10^10 to 10^12 candidates per multiset at n = 5. | The number of rule families is 2^40 = 1099511627776 on (2,2,2,2,2) and lies between 10^17 and 10^31 on the other five classes with product below 96. | `audit:encoding/rule_family_counts.py` |
| The only known ratio of consecutive values is M_5/M_4 = 4. | The determined ratios are M_4/M_3 = 3, M_5/M_4 = 4 and M_6/M_5 = 3. | `thm:exact-values` |
| `conj:lb-allN` (M_n ≥ 32·3^(n-4)) is proved at n = 5 only. | It holds at n = 5 and n = 6 and is open from n = 7, where 288 ≤ M_7 ≤ 864. | `thm:exact-values`, `cor:lower-quarter` |
| `cor:asymptotic` is conditional on the two conjectures. | It states 24^(1/4) ≤ liminf M_n^(1/n) without a condition. It states limsup M_n^(1/n) ≤ 3 under the condition that Dijkstra's three-state solution is valid for every n ≥ 3, as stated in the cited sources; the paper recomputes this validity for 3 ≤ n ≤ 8 only. The other statements are conditional on the conjectures. | `cor:lower-quarter`; Dijkstra 1974 and 1986 |
| Dijkstra 1974 is cited by "§3". | The note has no numbered sections; the citations give pp. 643 and 644. | `paper/references.bib` |

**Detector section and its appendix**

| statement in v1.1 | statement in v1.2 | evidence |
|---|---|---|
| Edge rule of the lifted-defect graph: the target is at the next step of the cycle, and the edge is fired by the mover of the step. | The companion note prints the rule of the code that produced the stored verdicts (`def:lifted`). Under the rule printed in v1.1 the graph has no directed cycle on any of the 97 records. | `audit:detectors/check_corpus.py`, `check_corpus.out` |
| A feasible LP and a firing Axis C agree on the corpus; the implication is missing. | A feasible LP implies that Axis C fires (`lem:lift-projection`, proved). Both detectors are silent on every valid system by construction, and the counts 93/97 and 97/97 carry information through the 87 candidate records only. | proof in the paper; `audit:detectors/check_corpus.out` |
| The corpus is stratified, with one representative per multiset and a driver seed. | The 19 core records are a sample from the lexicographic list of ordered state vectors (every 2nd, 16th and 91st of 26, 147 and 820 vectors, 8 per n, 2 s per vector, no random numbers). | `audit:detectors/selection_rerun.out` |
| The corpus has 87 candidate cycles. | The 87 candidate records carry 54 distinct sequences of configurations. | `audit:detectors/corpus_cycles.json`, `check_corpus.out` |
| At n = 9 the cycle-read dictionaries cover 0.06% to 0.08% of the rule entries. | They define 53% to 70% of the entries (107 to 133 of 183 to 224 contexts). | `audit:detectors/check_corpus.out` |
| The stripped tables have 168, 480, 1812 and 6876 triples. | On the four absorber records the dictionary of the cycle defines 51, 82, 99 and 108 of the 84, 114, 146 and 168 entries. | `audit:detectors/check_corpus.out` |
| The n = 11 sweep has a limit of 90 s per multiset. | The limit is 90 s per solver call. | `docs/axisc/` sweep scripts, `audit:detectors/sweep_check.out` |
| Axis C fired on 320 probes at n = 10 and 585 at n = 11 (unqualified). | 214 of the 320 and 473 of the 585 probes come from the SMT search; each is a cycle of length 2n with two states per processor and adds nothing to the probe on (2,...,2). | `audit:detectors/sweep_check.py`, `sweep_sample_regen.out` |
| An 11-variant perturbation suite leaves the verdicts unchanged. | The stored data cover three variants, each run on 11 records (33 runs). | `audit:detectors/README.md`; `docs/lean_docs/topo_revival/wave3/phaseW3_results.json` |
| c_self edges carry zero flow on all 19 core records; the shares are 66.5%, 33.5% and 0%. | In the stored run c_self edges carry flow on 4 of the 19 records; the pooled shares are 65.7% transport, 33.2% c_right, 0.3% c_left and 0.8% c_self of 642 edges. The figures 66.5%, 33.2% and 0.3% belong to the LP without c_self edges. | `audit:detectors/lp_resolve.out` |
| Reversing a cycle exchanges c_left and c_right on every record. | The reversed sequence is a candidate cycle on 7 of the 19 core records; on these the edge counts are exchanged, and the solver support follows on 6. | `audit:detectors/lp_resolve.out` |
| `f4b017b1f57687cc` is the SHA-256 hash of the corpus file. | It is a digest of the record list and not a hash of the file. | `audit:detectors/README.md` |
| The sample table of the corpus lists four sub-threshold rows that are not corpus records. | The sample table repeats ten rows of the full table of 29 records. | `corpus.json` |
| The Lean declarations `sk_nonempty_via_tube_small_n` and `sk_nonempty_via_tube_large_n` establish the step from a nonempty peel to a nonempty sink kernel. | Both depend on `sorry` placeholders. The proved bridge is `sk_nonempty_of_peelTube`. The large-n placeholder contradicts `thm:non-extension`. | `lean/LeanMn/LowerBound/SK/HammingTube.lean` |
| Feasibility of the LP changes at product B_n (sharpness probe). | Five further candidate records, at products 80 (n = 5) and 256 (n = 6), are LP-feasible; no cycle was returned at product 832 (n = 7). | `audit:detectors/selection_rerun.out` |
| {2^5, 3^3, 9} at n = 9 returned no cycle (memo only). | A rerun with the same limits returns no cycle on any of its 28 orderings; the outcome reflects the time limit, and the multiset is undecided. | `audit:detectors/n9_third_multiset.out` |
| A fourth detector ("axis D") fires on the four n = 9 records. | The sentence is removed; its raw data are not in the repository. | none |

**Section on approaches that failed, its appendix, and related work**

| statement in v1.1 | statement in v1.2 | evidence |
|---|---|---|
| Row T_μ of the table of cycle-level quantities has AUC 0.784. | That row was computed from the cycle length L. The table has a row L (AUC 0.784) and a row T_μ (AUC 0.821); T_μ = L/2 on 30 candidate records. | `python3 probes/audit_v1.2/landscape/currency_table.py` |
| At n = 9 every dynamical quantity reverses direction; the nine candidate cycles are more entropic than the strip cycle. | The strip record lies below all nine candidate records on L, T_μ, κ_mover, κ_total and H_joint, and inside their range on H_pos sum (12.08, with five records below and four above). | `audit:landscape/currency_table.out` |
| The 3-type balance identity closes to a residual of 4.9% (appendix). | The 4-type identity leaves 4.9% on average and the 3-type identity 2.7%. | `audit:landscape/landscape_raw_check.out` |
| The LP restricted to transport and sided edges failed to separate the corpus (appendix). | This LP is feasible on all 19 candidate records of its test and gives the verdict of the full LP on each of the 97 cycles; the appendix no longer lists it as a failure. | `audit:landscape/lp_restricted_check.out` |
| The restricted-class statement holds on 58/58 records of the n = 5 to 8 corpus plus n = 9 (68 records). | The 68 records are the 59 at n = 8 and the 9 at n = 9, and 58 of them are in the subclass; on the 87 candidate records the count is 74 of 74. | `audit:landscape/lp_restricted_check.py` |
| No local predicate characterizes membership (minimum accuracy 46.7%). | The minimum accuracy of the best single feature is 0.619 and that of the best pair of features is 0.690. | `audit:landscape/landscape_raw_check.out` |
| A sampled search in the three-consecutive-binary regime found no violator on about 16.9 million terminals across 26 seeds. | The search visited 16,908,958 terminal nodes from 26 seeds; 7 seeds are on vectors with three binary processors and 8 on (2,3,3,3,3,3); it ran to completion on 4 seeds. | `audit:landscape/landscape_raw_check.out` |
| The 4-type balance identity is cited from the 1985 report. | The citation is removed; the report contains no such identity. | `docs/arg_lcm/sources/stan-cs-85-1055.pdf` (the report) |
| Ghosh established the uniform 3-state lower bound. | Ghosh (1993) gave an alternative solution with four-state machines; the optimality of three states on rings of five or more machines is Corollaire 2.2 of Tchuente (1981). | `paper/references.bib` |
| Tchuente showed that in the uniform case the state count must be at least 3. | Proposition 2.1 of Tchuente: two states suffice if and only if the ring has at most four machines. | `paper/references.bib` |
| ARG statements (person, page, hypotheses, two claims). | See (c). | `docs/arg_lcm/arg_statement.md` |
| README and `CITATION.cff` gave counts of probe files and lines that disagreed with each other. | The README gives a recount; `CITATION.cff` gives no count. | `audit:landscape/README.md` |

**Corrections after the second audit of the v1.2 text**

The column on the left gives the statement of v1.1, or of the v1.2 text before
this audit where v1.1 had no such statement.

| earlier statement | statement in v1.2 | evidence |
|---|---|---|
| The six properties state Dijkstra's definition, and his legitimate states, the states with exactly one privilege, are property (2). | The six properties write Dijkstra's setting (central daemon, legitimate states connected) with three conventions, which `sec:prelim-five` lists: the good set is part of the system and need not contain every configuration with exactly one privileged processor; a rule is a function, so that a processor has at most one privilege; fairness concerns each processor. For the systems of `thm:non-extension` the numbers of configurations with one privileged processor and of good configurations are 25 and 18, 58 and 35, 93 and 52, 110 and 55, 263 and 64, 527 and 71 for n = 5, ..., 10. | `audit:models/one_privilege_counts.py`, `one_privilege_counts.out` |
| As the 1985 notes document (p. 76), Dijkstra's four-state solution does not close into a ring without modification. | The notes say that the two end processors do not look at each other. In the model of the paper a rule may ignore a neighbour, and the solution is a system on the ring (2,4,...,4,2); for n = 3, 4, 5, 6 and for both choices of the move when a machine has two privileges it satisfies the six properties, with a good cycle of 4(n-1) configurations. Larger n were not checked. No bound of the paper comes from this construction. | `audit:models/dijkstra_four_state.py`, `dijkstra_four_state.out` |
| `conj:tsided` (conjecture): for 5 ≤ n ≤ 8 the T+sided subgraph of the lifted-defect graph contains a directed cycle on every candidate good cycle below the product 32·3^(n-4). | False at n = 6 and at n = 7. The label `conj:tsided` is now on a proposition: for n = 6 and for n = 7 there is a candidate good cycle below the product whose lifted-defect graph contains no directed cycle. The two cycles of the proof are on (3,2,3,3,2,2), product 216, and on (3,3,2,3,3,2,2), product 648; the stored file holds 19 such cycles. At n = 5 and n = 8 the note has neither a proof nor a counterexample. The sink kernel is nonempty on each of the 19 cycles, and the proposition has no consequence for M_n. | `audit:detectors/tsided_counterexamples.json`, `tsided_counterexamples.out`, `tsided_counterexamples.py` |
| The Lean declaration `peelTube_nonempty_small_n` (a `sorry`) is an open obligation. | Its statement is false: it fails at n = 6 and at n = 7 on the cycles of the row above. The refutation compares the computation with the Lean definitions as read in the sources; no Lean check of it was run, and the Lean sources are unchanged. | `lean/KNOWN_ISSUES.md` (point 9), `audit:detectors/tsided_counterexamples.out` |
| The appendix on topological invariants keeps as a conjecture the statement that, for good cycles on a state vector without two cyclically consecutive entries 3, the circulation LP has a feasible flow on transport and sided edges alone. | The statement is false as a statement on all candidate good cycles: five of the 19 cycles of the row on `conj:tsided`, all at n = 7 and among them the cycle on (3,2,2,3,4,2,2), lie in the class and have acyclic lifted-defect graphs. The statement agrees with the LP on the 74 candidate records of the corpus that lie in the class. | `audit:detectors/tsided_counterexamples.out`, `audit:landscape/lp_restricted_check.out` |
| The all-binary candidate records have orbits of period L, and all other records have fixed points only. | Orbits of period L occur on four of the eight candidate records of the test: the three all-binary records and the record on (2,3,3,3,2,2,3) with L = 17. The other four candidate records and the two reference records have fixed points only. | `docs/lean_docs/topo_revival/wave1/phaseA_results.json`, `audit:landscape/landscape_raw_check.out` |
| The rank of the linking matrix depends on (n, L) only. | The two candidate records at n = 6 with L = 21, on (2,2,2,7,2,2) and (2,3,2,2,5,2), have ranks 4 and 6. The rank is not a function of (n, L) on the stored records, although the summary string of the result file says that it is. | the same two files |
| None of the tested topological invariants separates the two classes of records. | On the 13 records of the Forman-Ricci test the mean curvature lies between 7.50 and 11.12 on the 8 candidate records and between 13.18 and 30.18 on the 5 valid records. The number of vertices separates the same records (22 to 62 against 95 to 8723), and the test cannot distinguish the class from the size of the graph. No tested invariant separates the classes in a way that the size of the record does not explain. | `audit:landscape/landscape_raw_check.out` |
| The seeded search fixes the rule tables of a block of processors to those of the system on n - 1 processors. | The search fixes these tables after a relabelling of the states of each processor. The tables of the block in the larger system agree with those of the smaller one up to such a relabelling and are not equal to the stored tables. | `probes/satlab/seeded_core.py`, `probes/satlab/seeded_insert.py` |
| `docs/verify_witnesses.py` is the verifier of v1.0, unchanged; it prints `n=4, M_4=32`, `n=7, M_7=864` and `n=8, M_8=2592`. | The labels were corrected. The script prints `n=4, product 32 (system on (2,2,2,4))`, `n=5, M_5=96`, `n=6, M_6=288`, `n=7, M_7 <= 864` and `n=8, M_8 <= 2592`. The verifier function and the rule tables are unchanged. | `python3 docs/verify_witnesses.py` |
| A Python verifier checks all six properties of each system. | Each verifier accepts a system with a good set that is one directed cycle. The routine `verify_system` of `docs/verifier.py` tests properties (1) to (5) and does not test property (6) separately; connectedness holds for the single cycle that it returns. The function `verify` of `docs/verify_witnesses.py` takes one cycle as the good set from the start. | `docs/verifier.py`, `docs/verify_witnesses.py`; `audit:upper/verify_all_witness_json.out` |
| `probes/certs/` holds proofs of unsatisfiability for the seven formulas behind M_4 ≥ 24 and M_5 ≥ 96. | The directory holds the check records for the seven formulas and the proof files for six of them. The three proof files for (2,2,2,2,5) exceed 30 MB, are not in the repository, and are regenerated by `make_certs.py`. | `probes/certs/proofs/`, `probes/certs/certificates.json`, `probes/certs/README.md` |
| The 11 UNSAT answers at n = 6 are answers of kissat 4.0.4 (the result rows record no solver). | The rows do not record the solver. The job script is not in the release. By its description in `probes/satlab/results/README.md` it uses a `kissat` on the search path and otherwise builds kissat from the release tag `rel-4.0.4`; the stored output of the job begins with `solver: /tmp/kissat-src/build/kissat workers: 32`, which gives the path of the solver that the job built and no version. The version 4.0.4 rests on that description. By the same line the job ran 32 solver processes in parallel, and the solve times are times of single instances on a shared host. | `probes/satlab/results/README.md`, `probes/satlab/results/results_lb_n6_below_288.log` |

### (e) Additions in v1.2

1. **`thm:four-binaries` and `cor:lower-quarter`.** For n ≥ 5, a state vector
   with four cyclically consecutive binary processors carries no set of good
   configurations with properties (1) to (5) under the central daemon. Hence,
   for n ≥ 5, M_n ≥ M_n^rel ≥ 2^(n-⌈n/4⌉)·3^(⌈n/4⌉) ≥ 24^(n/4), with the
   values 72, 144, 288, 576, 1728, 3456 for n = 5, ..., 10, and the same bound
   holds for M_n^sub. The proof contains no computation. Two exact
   computations were run as checks of the proof:
   `probes/audit_v1.2/four_binaries/` (its `README.md` lists the commands).
2. **M_6 = 288, proved with computation.** The upper bound is the
   kernel-checked theorem `upper_bound_6`. For the lower bound, the 22
   classes of state vectors on six processors with product below 288 split
   into 11 classes that `thm:four-binaries` excludes and 11 classes on which
   kissat returns UNSAT on the formula of `prop:cnf` at full rank width. The
   result rows do not record the solver, and the job script is not in the
   release: by its description in `probes/satlab/results/README.md` the job
   built kissat from the release tag `rel-4.0.4`, and the first line of
   `probes/satlab/results/results_lb_n6_below_288.log` gives the path of the
   solver that it built and the number 32 of solver processes that it ran in
   parallel. No proof of unsatisfiability was produced for these 11
   answers. A
   second solver, cadical 3.1.0, returns UNSAT on the same 11 classes
   (`probes/satlab/results/results_lb_n6_cadical.jsonl`). Command:
   `python3 probes/satlab/verify_n6_lower_bound.py` (solver time of the
   stored runs: 14418.2 s; a run appends its rows to
   `probes/satlab/results/results_lb_n6_local.jsonl` and leaves the stored
   rows unchanged); with `--list` it prints the classification and the stored
   results and runs no solver.
3. **The SAT-encoding appendix (`app:sat-encoding`).** It contains the graph
   criterion for validity (`prop:graph-criterion`), the formula, the proof of
   its soundness and of its completeness at full rank width (`prop:cnf`), the
   criterion for the relaxed model (`prop:relaxed-criterion`), the tests of
   the program and the status of each solver answer.
4. **Certificates.** `probes/certs/` holds the check records for the seven
   formulas behind M_4 ≥ 24 and M_5 ≥ 96 and the proof files for six of them;
   the proof files for (2,2,2,2,5) are not in the repository and are
   regenerated by `make_certs.py`, which overwrites the stored records and
   ends with exit status 1 in the release state, because the Lean check for
   (2,2,2,2,5) is not run. For six of the seven classes,
   among them (2,2,2,3,3) and (2,2,3,2,3), the LRAT proof of cadical 3.1.0 is
   checked by the LRAT checker of the Lean 4 standard library (Lean 4.36.0).
   For (2,2,2,2,5) the LRAT proof was produced and its Lean check was not
   run; `thm:four-binaries` excludes that class without computation. The
   UNSAT answers behind M_5^rel ≥ 96 on the two classes of product 72 have no
   checked proof; they are answers of solvers on two encodings, which agree.
5. **Kernel-checked upper bounds for every n ≤ 10.** See (b).
6. **`prop:all-binary`**, with a proof, and `lem:binary-movers`.
7. **`prop:sol3v1-subset`: M_n^sub ≤ 2·3^(n-1) for 3 ≤ n ≤ 13.** The system
   on (2,3,...,3) of `sec:upper-sol3v1`, a variant of Dijkstra's three-state
   solution with one two-state processor, is valid in the subset-move model
   for these n. The statement is proved with computation, by enumeration of
   the graph of subset steps for each n, and there is no proof for general n;
   the run stops at n = 14, which did not finish within 180 s. Earlier drafts
   of v1.2 said that the paper gives no upper bound on M_n^sub below 3^n for
   n ≥ 5; that sentence was wrong. Command:
   `python3 probes/audit_v1.2/models/subset_moves_sol3v1.py`.

The notice in the paper lists items 1, 2 and 7, which state bounds, as its
additions.

### (f) Title of the paper and companion note

The title of the paper changed in v1.2: "Small-n Values and the Upper Bound
32·3^(n-4) through n = 10" became "Exact Values for n ≤ 6 and the Bounds
24^(n/4) ≤ M_n ≤ 32·3^(n-4) for 5 ≤ n ≤ 10". The sections on the detectors
and on the approaches that failed, their two appendices and the open
questions on them moved from the paper to the companion note
`paper/detector_note.pdf` (source `paper/detector_note.tex`), with their
cross-references adapted; no result of the paper depends on the note.

### Status for each n in v1.2

| n | lower bound | upper bound | status |
|---|---|---|---|
| 3 | 8, because every state count is at least 2 | 8, kernel-checked (`upper_bound_3`) | M_3 = 8 |
| 4 | 24, proved (`prop:all-binary`); also `M_4_lower` of `LeanMn` and a complete SAT search with a checked LRAT proof | 24, kernel-checked (`upper_bound_4`) | M_4 = 24 |
| 5 | 96, proved with computation: `thm:four-binaries` on four classes, two checked LRAT proofs on the other two | 96, kernel-checked (`upper_bound_5`) | M_5 = 96 |
| 6 | 288, proved with computation: `thm:four-binaries` on 11 classes, UNSAT answers of two solvers on the other 11, no checked proof | 288, kernel-checked (`upper_bound_6`) | M_6 = 288 |
| 7 | 288, proved (`cor:lower-quarter`) | 864, kernel-checked | open |
| 8 | 576, proved | 2592, kernel-checked | open |
| 9 | 1728, proved | 7776, kernel-checked | open |
| 10 | 3456, proved | 23328, kernel-checked | open |
| 11 to 16 | 2^(n-⌈n/4⌉)·3^(⌈n/4⌉), proved | 4·3^(n-2), Python-verified | open |
| 17, 18 | the same | 4·3^(n-2), with a log record of the check only | open |
| ≥ 19 | the same | 3^n (Dijkstra) | open |

The conjecture that a valid system with product 32·3^(n-4) exists for every
n ≥ 5 (`conj:ub-allN`) holds for n ≤ 10 and is open from n = 11: no system
with product 32·3^7 at n = 11 is known to this work. The question whether
limsup M_n^(1/n) < 3 is open. The upper bound 3^n for n ≥ 19 is cited from
Dijkstra (1974, 1986); the paper recomputes the validity of the three-state
solution for 3 ≤ n ≤ 8 only.

## Version 1.1 (2026-11-29): correction to v1.0

This section holds the text of the correction notice of v1.1. Notes in
italics mark the sentences that v1.2 supersedes or corrects. The headings are
one level lower than in the notice, the heading of the status table has the
words "in v1.1" added, the lines are wrapped again, and "this release" means
v1.1. No other change was made to the sentences of the notice.

This notice applies to v1.1 (corrected) of the paper and of this repository,
dated 2026-11-29. The corrected paper is `paper/main.pdf`, "Minimum State
Products on Dijkstra's Token Ring: Small-n Values and the Upper Bound
32·3^(n-4) through n = 10". M_n is the least product of the state counts over
the valid self-stabilizing token rings on n sites in Dijkstra's central-daemon
model.

*(v1.2: the definition of M_n is stated at the top of this file, with the
points in which it differs from Dijkstra's text.)*

### What v1.0 claimed

1. Exact values M_3 = 8, M_4 = 24, M_5 = 96, M_6 = 288, M_7 = 864, M_8 = 2592
   and M_9 = 8748. For n = 5, ..., 9 the lower bounds were stated as backed by
   replayable certificates from the exhaustive search of Appendix C.
2. No valid system with product 7776 at n = 9, a ratio M_9/M_8 = 27/8, and a
   crossover ("phase transition") between two families of systems at n = 9.
3. A conjecture M_n = 4·3^(n-2) for all n ≥ 9, with the Axis C detector sweeps
   at n = 10 and n = 11 presented as support for its lower-bound half.

### What is retracted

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

   *Superseded in part by v1.2: the retraction of the v1.0 certificates
   stands, and M_7 = 864 and M_8 = 2592 remain upper bounds only. The value
   M_6 = 288 is established in v1.2 by a different computation (Version 1.2,
   item (e) 2).*
3. **The cycle lengths of the ternary-strip systems were misreported.** v1.0
   gave L = n^2 - 2n + 8 for the CLB systems and L = (n+2)(n+3)/2 - 5 for the
   CUP-2 systems. Both families have the same good cycle, of length
   L = 3n - 2. The two expressions count a larger set: the configurations from
   which exactly one processor is privileged along every execution. The
   validity of these systems and the bound M_n ≤ 4·3^(n-2) are not affected.
   Check: `cd probes && python3 strip_cycle_stats.py 5 10`.

### The two new systems

| n | state vector | product | v1.0 value 4·3^(n-2) | good cycle length | firings per site |
|---|---|---|---|---|---|
| 9 | (2,2,3,4,3,3,3,3,2) | 7776 = 32·3^5 | 8748 | 64 | [2,6,14,16,6,6,7,5,2] |
| 10 | (2,2,3,4,3,3,3,3,3,2) | 23328 = 32·3^6 | 26244 | 71 | [2,6,14,16,6,6,9,7,3,2] |

The n = 9 system has 7712 bad configurations, and its longest bad path has
125 moves. The rule tables are in `witnesses/witness_n9_p7776.json` and
`witnesses/witness_n10_p23328.json`. Three independent checks accept both
systems:

- `docs/verify_witnesses.py`, the verifier of v1.0, unchanged;

  *Corrected in v1.2: the labels that this script prints were corrected
  (Version 1.2, item (d), table on the second audit); the verifier function
  and the rule tables are unchanged.*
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

*(v1.2: the times 95 s and 318 s of v1.1 have no stored log. The project now
uses Lean 4.36.0 in place of Lean 4.28.0; the recorded build took 142 s for
the n = 9 module and 474 s for the n = 10 module on one core.)*

### Why v1.0 was wrong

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

*Added in v1.2: on the two all-binary inputs the cap excludes nothing,
because every cycle of good configurations on an all-binary ring has 2n
configurations (`prop:all-binary`).*

### What stands

- The Lean theorems of v1.0: M_4 = 24 (`M_4_eq_24`), M_n ≤ 32·3^(n-4) for
  n = 5, ..., 8 (`upper_bound_small`) and M_n ≤ 4·3^(n-2) for n = 4, ..., 10
  (`upper_bound_cert`). The Python-verified ternary-strip systems through
  n = 18.

  *(v1.2: the three Lean theorems of v1.0 state less than v1.0 and v1.1 said:
  their predicate has properties (2) to (6) without liveness, and two of them
  do not fix the number of processors. The bounds M_4 ≤ 24,
  M_n ≤ 32·3^(n-4) for n = 5, ..., 10 and M_n ≤ 4·3^(n-2) for n = 4, ..., 10
  are now kernel-checked in `TokenRing` (Version 1.2, item (b)). The
  ternary-strip systems were rebuilt and checked in Python for
  n = 5, ..., 16; for n = 17 and n = 18 only a log record exists.)*
- M_5 = 96 under the relaxed-connectedness convention (`thm:m5rel`).

  *Corrected in v1.2: this convention is the central daemon without
  connectedness. It is not the model of the 1985 seminar (Version 1.2,
  item (a)).*
- The detector constructions and the per-record corpus verdicts, as facts
  about the stored records. Sink-kernel monotonicity. The catalog of failed
  approaches. The analysis of ARG's 1985 bound, as a statement about ARG's
  functional.

  *Corrected in v1.2: the verdicts are facts about the lifted-defect graph
  that the code builds, which is not the graph that v1.1 printed; several
  numbers of the detector section and of the catalog were wrong; and the
  description of ARG's statement was wrong (Version 1.2, items (c) and (d)).
  The evaluation of ARG's functional is retained.*
- M_4 ≥ 24 and M_5 ≥ 96 are confirmed in this release by complete SAT runs,
  which return UNSATISFIABLE on (2,2,2,2) and on all six classes of state
  vectors with product below 96 at n = 5. Rerun them with
  `python3 probes/satlab/verify_small_n_lower_bounds.py` (needs `kissat`).

  *Added in v1.2: a proof of M_4 ≥ 24 without a solver, a proof that
  excludes four of the six classes at n = 5, and checked proofs of
  unsatisfiability (Version 1.2, item (e)).*

Sink-kernel monotonicity implies that the sink kernel is empty on the good
cycles of the two new systems, and the verification script confirms it. The
n = 10 sweep of v1.0 covered all 291 multisets with product below 26244,
including {2^3, 3^6, 4}, and Axis C fired on every probe. A valid system
exists on that multiset; the sweep did not reach its good cycle. A detector
that fires on every tested probe gives no information about a multiset.

### Status for each n in v1.1

*Superseded by the table "Status for each n in v1.2" above.*

| n | status in v1.1 |
|---|---|
| 3 | M_3 = 8. Exact, trivial. *(v1.2: the lower bound holds because every state count is at least 2; the upper bound is kernel-checked as `upper_bound_3`.)* |
| 4 | M_4 = 24. Exact: Lean theorem `M_4_eq_24`; the lower bound is also confirmed by complete SAT. *(v1.2: the theorem `M_4_eq_24` of `LeanMn` states properties (2) to (6) without liveness. Its part `M_4_lower` gives the lower bound, which `prop:all-binary` also proves; the upper bound is kernel-checked as `upper_bound_4`.)* |
| 5 | M_5 = 96. Exact: Lean upper bound; lower bound by complete SAT on all six classes with product below 96. The Appendix C stream covers one class. *(v1.2: the Lean upper bound of v1.1 states properties (2) to (6) without liveness; the upper bound is kernel-checked as `upper_bound_5`. The lower bound rests on `thm:four-binaries` for four classes and on two checked LRAT proofs for the other two.)* |
| 6 | M_6 ≤ 288. Of the 22 classes with product below 288, 17 have a completed negative computation of mixed rigor and 5 have none: (2,2,2,2,2,6), (2,2,2,2,2,7), (2,2,2,2,3,5), (2,2,2,2,2,8), (2,2,2,2,4,4). |
| 7 | M_7 ≤ 864. No complete search was run. |
| 8 | M_8 ≤ 2592. No lower-bound search below 2592 was run. |
| 9 | M_9 ≤ 7776. No lower bound from this work. |
| 10 | M_10 ≤ 23328. No lower bound from this work. |

For every n ≥ 6 the only proved lower bound is the classical M_n > 2^n of the
1985 Stanford seminar.

*Superseded by v1.2: the five classes at n = 6 without a computation all have
four cyclically consecutive binary processors and are excluded by
`thm:four-binaries`; M_6 = 288; the lower bounds for n ≥ 7 are those of
`cor:lower-quarter`; and the attribution to the 1985 seminar was wrong
(Version 1.2, item (c)).*

### The revised conjectures

- **Upper bound.** For every n ≥ 5 a valid system with product 32·3^(n-4)
  exists on a state vector with multiset {2^3, 4, 3^(n-4)}. This is checked
  for n = 5, ..., 10: in `lean/` for n ≤ 8 and in `lean-counterexample/` for
  n = 9 and n = 10. The ternary-strip bound 4·3^(n-2) is weaker; it is the
  best explicit bound for 11 ≤ n ≤ 18, and for n ≥ 19 only 3^n is known.

  *(v1.2: the theorems of `lean/` for n ≤ 8 state properties (2) to (6)
  without liveness; the kernel-checked theorems for n = 5, ..., 10 are all in
  `lean-counterexample/`. The ternary-strip bound is the smallest upper bound
  of the paper for 11 ≤ n ≤ 16; for n = 17 and n = 18 its check exists as a
  log record only, and for n ≥ 19 the paper relies on Dijkstra's 3^n.)*
- **Lower bound.** M_n ≥ 32·3^(n-4) is proved at n = 5 only. For n ≥ 6 it is a
  tentative conjecture, with partial evidence at n = 6 and n = 7 and none for
  n ≥ 8. M_9 could be smaller than 7776.

  *Superseded by v1.2: the bound holds at n = 5 and n = 6 and is open from
  n = 7. The proved bounds at n = 9 are 1728 ≤ M_9 ≤ 7776.*
- If both hold, then M_n = 32·3^(n-4) for all n ≥ 5 and M_n^(1/n) tends to 3.
- The only ratio of consecutive values that is known is M_5/M_4 = 4.

  *Superseded by v1.2: the determined ratios are M_4/M_3 = 3, M_5/M_4 = 4 and
  M_6/M_5 = 3.*

### How the new systems were found

The systems come from a SAT encoding of validity, solved with kissat; an
independent verifier re-checks every model. The unseeded search timed out at
n = 9 after 20 h per orientation. A seeded search fixes the rule tables of
the sites of sizes (2,3,4) around the quaternary site of the n = 8 witness
and solves for the other sites; it returned the n = 9 system in 117 s. A
five-site block from the n = 9 system gave the n = 10 system in 442 s.
Commands and raw results are in `probes/satlab/`. A timeout or a seeded
UNSATISFIABLE answer decides nothing about a multiset.

*Corrected in v1.2: the search fixes these rule tables after a relabelling of
the states of each processor, and the tables of the block in the larger system
are not equal to the stored tables of the smaller one (Version 1.2, item
(d)).*

### Material preserved from v1.0

Research logs, memos, probe scripts with their stored outputs, data files and
the Lean sources under `lean/` are preserved as released in v1.0. They may
state the retracted claims: M_9 = 8748, M_n ≥ 4·3^(n-2) for n ≥ 9, a phase
transition at n = 9, and exact values at n = 6, 7, 8. This covers
`exploration_logs/`, `docs/lean_docs/`, `docs/arg_lcm/`, `docs/axisc/`,
`docs/currency/`, `docs/m5rel/`, `docs/parity/`, the memos at the top level of
`docs/`, `probes/` (outside `probes/satlab/`), and the comments and open
statements in `lean/`. The labels printed by `docs/verify_witnesses.py`, such
as `M_6=288`, name the product of a stored system and are upper bounds.

*(v1.2: M_6 = 288 is now proved with computation, and the retracted exact
values are those at n = 7 and n = 8. The preserved files may also state the
attributions that v1.2 corrects. The directories `probes/certs/` and
`probes/audit_v1.2/` are of v1.2 and are not preserved material, and
`lean/KNOWN_ISSUES.md` lists the wrong comments and the false statements in
`lean/`. The labels of `docs/verify_witnesses.py` were corrected in v1.2: it
prints `n=4, product 32 (system on (2,2,2,4))`, `n=5, M_5=96`, `n=6, M_6=288`,
`n=7, M_7 <= 864` and `n=8, M_8 <= 2592`. The labels of the summary of
`probes/exhaustive_search/driver.py` were corrected in the same way. Section,
appendix and table numbers in this notice and in the preserved files are those
of v1.0 and v1.1: their "Appendix C" is the appendix on the exhaustive-search
procedure, Appendix B of the v1.2 paper (`app:exhaust`), and their detector
and failed-approach sections are in the companion note.)*

Six reference documents were corrected in place and carry a dated note:
`docs/witness_primer.md`, `docs/witnesses.md`, `docs/witnesses.tex` (with its
PDF), `docs/parity/parity_runner_README.md`, and `README.md` and
`REJECTION_STREAM.md` under `probes/exhaustive_search/`.
