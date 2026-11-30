# Minimum state product for self-stabilizing token rings

[![DOI](https://zenodo.org/badge/1178892429.svg)](https://doi.org/10.5281/zenodo.19744462)

Companion artifact for the paper
**"Minimum State Products on Dijkstra's Token Ring: Exact Values for
n ≤ 6 and the Bounds 24^(n/4) ≤ M_n ≤ 32·3^(n-4) for 5 ≤ n ≤ 10."**
Versions 1.0 and 1.1 of the paper had the title "Minimum State Products on
Dijkstra's Token Ring: Small-n Values and the Upper Bound 32·3^(n-4) through
n = 10."

This is version 1.2 (corrected). The badge DOI
[10.5281/zenodo.19744462](https://doi.org/10.5281/zenodo.19744462)
resolves to the latest version. The Zenodo record of v1.2 is
[10.5281/zenodo.24691249](https://doi.org/10.5281/zenodo.24691249), the
record of v1.1 is
[10.5281/zenodo.24667729](https://doi.org/10.5281/zenodo.24667729), and the
superseded v1.0 record is
[10.5281/zenodo.19744463](https://doi.org/10.5281/zenodo.19744463).

## Results

**Model.** A ring of n processors; processor i has m_i states and a rule that
reads its own state and the states of its two neighbours. The setting is that
of Dijkstra (1974): a central daemon, and legitimate configurations that can
be reached from one another. The set of good configurations is part of the
system, and a system is valid when this set satisfies six properties:
liveness, mutual exclusion, closure, convergence, fairness and connectedness.
M_n is the minimum of the product m_0 ··· m_(n-1) over the valid systems on n
processors. The definition differs from Dijkstra's text in three points, which
the paper lists (`sec:prelim-five`): the good set is chosen with the system
and need not contain every configuration with exactly one privilege; a rule
is a function, so that a processor has at most one privilege; and fairness is
stated for each processor.

**Exact values.** M_3 = 8, M_4 = 24, M_5 = 96 and M_6 = 288.

- M_3 ≥ 8 holds because every m_i is at least 2, and M_4 ≥ 24 is proved.
- M_5 = 96 is proved with computation. Up to rotation and reflection, six
  classes of state vectors have product below 96. A theorem of the paper
  excludes four of them without computation. For the other two, (2,2,2,3,3)
  and (2,2,3,2,3), the lower bound depends on two proofs of unsatisfiability,
  which the LRAT checker of the Lean 4 standard library accepts.
- M_6 = 288 is proved with computation. Of the 22 classes with product below
  288, the same theorem excludes 11. On each of the other 11 the SAT solver
  kissat returns UNSAT on a formula that is satisfiable if and only if
  the state vector carries a valid system. No proof of unsatisfiability was
  produced or checked for these 11 answers. A second solver, cadical 3.1.0,
  returns UNSAT on the same 11 classes
  (`probes/satlab/results/results_lb_n6_cadical.jsonl`). The result rows of
  the 11 kissat runs do not record the solver. The job script is not in the release. By its description in
  `probes/satlab/results/README.md` the job built kissat from the release tag
  `rel-4.0.4`; the first line of the stored output of the job,
  `results_lb_n6_below_288.log`, gives the path of the solver that the job
  built and shows that it ran 32 solver processes in parallel, so that the
  solve times are times of single instances on a shared host. No stored
  output records the version of the solver.

**Upper bounds.** M_n ≤ 32·3^(n-4) for 5 ≤ n ≤ 10 (products 96, 288, 864,
2592, 7776, 23328), by explicit systems. The Lean kernel checks them in the
self-contained Lean project `lean-counterexample/` (library `TokenRing`, Lean
4.36.0, no Mathlib). Each theorem states the number of processors and a
predicate with liveness, mutual exclusion, closure, convergence and fairness
for a good set that is given as one explicit cycle; connectedness is not a
separate conjunct, and the equivalence of the predicate with the six
properties is not formalised (`app:lean`). Each theorem depends on the axioms
`propext` and `Quot.sound` only. The
systems behind M_3 ≤ 8 and M_4 ≤ 24 are checked in the same way.

**Lower bound for n ≥ 5.** No state vector with four cyclically consecutive
two-state processors carries a valid system (`thm:four-binaries`; the proof
contains no computation). Hence

    M_n ≥ 2^(n-⌈n/4⌉) · 3^(⌈n/4⌉) ≥ 24^(n/4)    for n ≥ 5,

with the values 72, 144, 288, 576, 1728, 3456 for n = 5, ..., 10. The bound
also holds without the connectedness property, and in the model of Problem 4
of Knuth's 1985 problem seminar, in which any nonempty subset of the
privileged processors may move in one step. For the minimum M_n^sub of that
model it gives liminf (M_n^sub)^(1/n) ≥ 24^(1/4) > 2, which answers the
second question of Problem 4 positively. The notes of the 1985 seminar record
the statement on four two-state processors in a row as a remark of Roger F.
Crew, for rings of more than five processors and without a proof (p. 75). A search of the literature after 1985 found no published proof of this
remark of the notes or of the inequality liminf (M_n^sub)^(1/n) > 2;
`docs/literature_search_v1.2.md` (dated 2026-11-30) lists the queries, the
works read and the works that could not be obtained. The search found one lower bound on the number of
configurations announced for a related model (V. Villain, Dagstuhl Seminar
Report 220, 1998), of which we obtained the abstract only; if it holds in the
model of the notes, it implies this inequality as well (section Related work
of the paper).

**Relaxed model.** Without the connectedness property the minimum at n = 5
is 96 as well (M_5^rel = 96, proved with computation). At n = 6 the relaxed
minimum is not determined: the proved bounds are 144 ≤ M_6^rel ≤ M_6 = 288,
and the SAT search behind M_6 ≥ 288 encodes the six properties and gives no
bound on M_6^rel.

**Open.** For n ≥ 7 the gap between the lower and the upper bound is open:
288 ≤ M_7 ≤ 864, 576 ≤ M_8 ≤ 2592, 1728 ≤ M_9 ≤ 7776 and
3456 ≤ M_10 ≤ 23328. The conjecture that a valid system with product
32·3^(n-4) exists for every n ≥ 5 is open from n = 11; no system with product
32·3^7 at n = 11 is known to this work. The question whether
limsup M_n^(1/n) < 3 is open, in each of the three models. The bound
limsup M_n^(1/n) ≤ 3 is conditional on the validity of Dijkstra's three-state
solution for every n, which the paper cites and has recomputed for
3 ≤ n ≤ 8 only. The exact values are values of M_n, the minimum in Dijkstra's
setting. The upper bounds hold for M_n and, because a system that is valid in
that setting is valid without the connectedness property, for the relaxed
minimum M_n^rel. They do not transfer to the model with subset moves: the
systems behind M_4 ≤ 24 and M_n ≤ 32·3^(n-4) are not valid under subset
moves. For M_n^sub the upper bound of the paper is 2·3^(n-1) for
3 ≤ n ≤ 13: the system on (2,3,...,3), a variant of Dijkstra's three-state
solution with one two-state processor, is valid under subset moves for these
n (`prop:sol3v1-subset`; verified by enumeration for each n, no proof for
general n; `python3 probes/audit_v1.2/models/subset_moves_sol3v1.py`). At
n = 5 this gives 96 ≤ M_5^sub ≤ 162, and at n = 4 the value is
M_4^sub = 16. For n ≥ 14 the upper bound on M_n^sub is the bound 3^n that
the 1985 notes state. For n ≥ 6 the paper determines neither M_n^rel nor
M_n^sub.

**Ternary strip.** The systems on (2,3,...,3,2), with product 4·3^(n-2), are
kernel-checked for n = 4, ..., 10 and verified in Python for n ≤ 16. For
n = 17 and n = 18 a log records the check, and its output is not stored. The
product exceeds 32·3^(n-4) by the factor 9/8.

**Detectors and invariants.** The companion note
`paper/detector_note.pdf` describes tests on single candidate cycles (the
circulation and sink-kernel detectors) and invariants that were tried. This
material formed two sections of the paper in v1.1, and v1.2 moved it to the
note. It supports no bound on M_n, and no result of the paper depends on it.
Version 1.1 conjectured that a certain subgraph (T+sided) of the
lifted-defect graph contains a directed cycle for every candidate cycle below
the product 32·3^(n-4) at n = 5, ..., 8. The statement is false at n = 6 and
at n = 7; the note states this as a proposition (label `conj:tsided`), and the counterexamples are stored in
`probes/audit_v1.2/detectors/tsided_counterexamples.json`. A second
conjecture of v1.1, that on state vectors without two cyclically consecutive
entries 3 the circulation LP has a feasible flow on transport and sided edges
alone, is false as a statement on all candidate good cycles: five of the
stored cycles, all at n = 7, lie in this class and have acyclic lifted-defect
graphs (appendix B.8 of the note, item 5). The conjecture of the note on the
sink kernel for n = 5, ..., 8 (`conj:axis-c`) remains open.

Version 1.2 corrects versions 1.0 and 1.1. [`CORRECTION.md`](CORRECTION.md)
lists every correction with its evidence. Version 1.0 stated M_9 = 8748 and
exact values at n = 7 and n = 8; these statements are retracted.

## Quick verification

Every command starts at the root of the repository. The times are those of
one run on one core of a laptop on 2026-11-30, unless a line says otherwise.
The Python commands need Python 3.11 or newer and the standard library only.
Some need the SAT solvers `kissat` (4.0.4) or `cadical` (3.1.0) on `PATH`.

| command | what it checks | needs | time |
|---|---|---|---|
| `python3 docs/verify_witnesses.py` | the stored systems at n = 5, 6, 7, 8 (products 96, 288, 864, 2592) and a system on (2,2,2,4), on all six properties | none | 1 s |
| `python3 probes/satlab/verify_new_witnesses.py` | the systems at n = 9 and n = 10 (products 7776 and 23328), with two verifiers | none | 4 s |
| `python3 probes/satlab/verify_small_n_lower_bounds.py` | UNSAT on (2,2,2,2) and on the six classes with product below 96 at n = 5 | kissat | 62 s |
| `python3 probes/satlab/verify_n6_lower_bound.py --list` | the 22 classes at n = 6 with product below 288: 11 excluded by the theorem, 11 with a stored UNSAT row; runs no solver | none | 1 s |
| `python3 probes/satlab/verify_n6_lower_bound.py` | repeats the 11 solver runs behind M_6 ≥ 288; appends its rows to the file given by `--out` (default `probes/satlab/results/results_lb_n6_local.jsonl`, not a stored file) and leaves the stored rows unchanged | kissat | not rerun; 14418 s of solver time in the stored runs, which a job made with 32 solver processes in parallel |
| `python3 probes/certs/crossval.py controls` | positive and negative controls of three decision procedures (two SAT encodings and an explicit search); rewrites `probes/certs/results/controls.json` | kissat, cadical, a C compiler | 63 s |
| `python3 probes/certs/make_certs.py` | rebuilds the seven formulas behind M_4 ≥ 24 and M_5 ≥ 96, runs both solvers and repeats the proof checks. It overwrites the stored files `certificates.json`, `CERTIFICATES.md`, `SHA256SUMS` and `.gitignore` of `probes/certs/`, and in the release state it ends with exit status 1 (no check failed; the Lean check for (2,2,2,2,5) was not run) | kissat, cadical, Lean 4.36.0 | not rerun; 4 min 56 s in the recorded run; see `probes/certs/README.md` |
| `python3 probes/audit_v1.2/four_binaries/local_algebra.py` | the tables of the proof of `thm:four-binaries` | none | 2 s |
| `python3 probes/audit_v1.2/four_binaries/end_to_end.py 2,2,2,2,2 500` | the steps of that proof on every candidate cycle of (2,2,2,2,2) | none | 1 s |
| `python3 probes/audit_v1.2/four_binaries/end_to_end.py 3,2,2,2,2 500` | the same on (3,2,2,2,2) | none | 1 s |

`probes/audit_v1.2/four_binaries/README.md` gives the commands for the other
state vectors, (4,2,2,2,2), (2,2,2,2,2,2), (3,2,2,2,2,2) and (3,2,2,2,2,3),
and for the control; they were not run again for this file, and their stored
outputs are next to the scripts. The proof of `thm:four-binaries` does not
depend on these scripts.

**Kernel check of the upper bounds.** Requires
[elan](https://github.com/leanprover/elan); the toolchain
`leanprover/lean4:v4.36.0` is pinned by `lean-counterexample/lean-toolchain`.
The project has no dependency, and there is no cache to download.

```bash
cd lean-counterexample
lake build
```

This builds the root module `TokenRing` and the 25 modules that it imports.
In the recorded run (Linux, one core, 16 GB of memory) each module was built
by a command of its own, in the order of `lean-counterexample/CHECK_ON_LINUX.md`,
and the 27 commands took 2312 s together. The three modules on ten processors
took between 474 s and 581 s each, the three modules on nine processors
between 142 s and 167 s each, and every other module less than 49 s. The
largest peak memory was 1.06 GB (maximum resident set size 1035612 kB,
`StripCup2_10`). The build was not repeated for this file.
To check one system, build its module, for example
`lake build TokenRing.Absorber5` (n = 5) or
`lake build TokenRing.N9Counterexample` (n = 9). The proofs use
`decide +kernel`; no file of the project uses `native_decide`, and the
modules that the root module imports contain no `sorry`. The summary theorems are in
`TokenRing/UpperBounds.lean` and `TokenRing/UpperBoundsClb.lean`:
`upper_bound_3`, ..., `upper_bound_10`, `strip_4`, ..., `strip_10` and
`strip_clb_5`, ..., `strip_clb_10`. See `lean-counterexample/README.md`.

On Linux with Lean 4.36.0, the commands `lake check --paranoid` and
`lake comparator --paranoid` accept the project in six proof checkers, and
the second command finds each of the 23 statements of `comparator.json` in
the root module with no axiom other than `propext` and `Quot.sound`. The
directory `lean-counterexample/linux_check_logs/` holds the build log and the
outputs of these two commands.

[`REVIEWER.md`](REVIEWER.md) gives one row for each claim of the paper, with
its status, the command or file that checks it, and the time.

## Layout of the repository

- `CORRECTION.md`: the correction record for v1.1 and v1.2.
- `REVIEWER.md`: the map from each theorem, proposition, corollary and
  conjecture of the paper to its status and to a command or a file.
- `paper/`: the paper source (`main.tex`, `references.bib`) and built
  PDF (`main.pdf`), and the companion note on the detectors and on the
  approaches that failed (`detector_note.tex`, `detector_note.pdf`).
- `lean-counterexample/`: the self-contained Lean 4 project `TokenRing` (no
  Mathlib), in which the Lean kernel checks the systems behind the upper
  bounds for n = 3, ..., 10 and the ternary-strip systems for n = 4, ..., 10.
- `witnesses/`: the rule tables of these systems as JSON files, from which
  the modules of `TokenRing` are generated.
- `lean/`: the Lean 4 / Mathlib development `LeanMn`. It is secondary: its
  validity predicate has no liveness clause (see `lean/KNOWN_ISSUES.md`).
  Build it with `lake build LeanMn`. A bare `lake build` builds nothing,
  because the package declares no default target.
- `probes/satlab/`: the SAT encoding, the seeded searches that found the
  systems at n = 9 and n = 10, the verification scripts of the table above,
  and the raw solver results. See `probes/satlab/README.md`.
- `probes/certs/`: the records of the proof checks for the seven formulas
  behind M_4 ≥ 24 and M_5 ≥ 96, and the proofs of unsatisfiability for six
  of them; the proof files for (2,2,2,2,5) exceed 30 MB and are regenerated
  by `make_certs.py`, which overwrites the stored records and ends with exit
  status 1 in the release state. See `probes/certs/README.md` and
  `probes/certs/CERTIFICATES.md`.
- `probes/audit_v1.2/`: the computations that were run for the v1.2 revision,
  one subdirectory per part of the paper or of the companion note (`models`,
  `upper`, `detectors`, `landscape`, `encoding`, `four_binaries`). Its `README.md` gives the
  commands, and each
  `.out` file is the stored output of a command.
- `probes/`: the full set of Python research probes (2,199 `.py` files,
  644,491 lines, counted without the v1.2 audit scripts in
  `probes/audit_v1.2/`; the commands are in
  `probes/audit_v1.2/landscape/README.md`), shipped as a research record.
  The paper's computational
  statements and the companion note's appendix of failed approaches cite scripts from this
  set. The top level collects the primary Claude-agent probe lineage
  (2,005 scripts); `probes/gpt/` collects a parallel GPT-agent lineage
  (66 probes + 14 pytest regression tests). `docs/ra_le_workflow.md`
  describes the dual-agent methodology used to cross-check results.
- `docs/`: the independent Python verifier, research memos, and the
  RA / PA / LE workflow documentation.
- `docs/lean_docs/`: Lean-program findings memos, post-mortems, plans,
  roadmaps, and the per-session audit trail.
- `exploration_logs/`: 30 chronological narrative research logs
  spanning the Python-probe and Lean-formalization sides of the program.
- `corpus.json`, `corpus_canonical.json`, `artifacts/rejections/` and
  `probes/exhaustive_search/coverage_manifest.json`: datasets cited in the
  paper and in the companion note. See the manifest appendices of the two
  documents for the full list.
- `requirements.txt`: pinned Python dependencies (numpy, scipy,
  z3-solver, more-itertools). Only required for the exploratory probes
  that use z3 / scipy.

The volume is deliberate: the results that remain in the paper come from a
much larger exploratory program, and the record of that program is part of
the artifact.

Research logs, memos, probe scripts with their stored outputs, data files and
the Lean sources under `lean/` are preserved as released in v1.0. They may
state claims that are retracted or corrected. `CORRECTION.md` lists the
directories.

## Start here

1. Read `CORRECTION.md`.
2. Read `paper/main.pdf`.
3. Open `REVIEWER.md`: each claim of the paper is paired with its status and
   a command or a file.
4. Skim `docs/ra_le_workflow.md` for the research-workflow methodology.
5. See [Reproducing the results](#reproducing-the-results) below for
   build, verify, and re-run instructions.
6. `docs/lean_docs/lb_all_paths_history.md` is the master ledger of
   attempted lower-bound routes. `exploration_logs/` collects 30
   chronological narrative logs from both agent lineages: the Python probe
   side (`exploration_log_clb.md`, `exploration_log_cup2.md`,
   `exploration_log_3cb_*.md`, `exploration_log_allkiller.md`,
   `exploration_log_glb.md`, `exploration_log_m9_lb.md`, etc.) and the Lean
   formalization side (`exploration_log_lean.md`, `exploration_log_lb.md`,
   `exploration_log_ax.md`, etc.). These files are the day-to-day research
   record of v1.0 and are not edited.

## Scope

**The two Lean developments.** The project `lean-counterexample/`
(`TokenRing`) carries the formal support of the upper bounds. Its predicate
`IsValidSelfStabilizingSystem` has a liveness conjunct, its statements give
the number of processors, and its checks run in the Lean kernel. The
equivalence of the predicate with the six properties of the paper is an
argument on the finite configuration graph and is not formalised. M_n and
lower bounds on it are not formalised in this project.

The Mathlib development in `lean/` (`LeanMn`) is separate and secondary. It
has two targets. The package declares no default target: a bare `lake build`
prints `Build completed successfully (0 jobs)` and checks nothing.

- `lake build LeanMn` checks the theorems that the paper cites from this
  development: `M_4_eq_24`, `upper_bound_small` (n = 5, ..., 8) and
  `upper_bound_cert` (n = 4, ..., 10). Its modules contain no `sorry`.
- `lake build LeanMn.Research` compiles the sink-kernel lower-bound program
  of v1.0. It builds with 5 `declaration uses sorry` warnings. The n = 9
  system refutes its statements for n ≥ 9 (see
  [The research tree](#the-research-tree-v10-lower-bound-program)).

What the theorems of `LeanMn` state:

- The validity predicate is `LeanMn.valid` (`lean/LeanMn/Dijkstra.lean`). It
  says that the system has a good cycle and that the relation of moves
  between configurations off the cycle is well founded. A good cycle is a
  list of pairwise distinct configurations, each with exactly one privileged
  processor, closed under the move of that processor, on which every
  processor moves.
- The predicate has **no liveness clause**. It does not say that every
  configuration has a privileged processor. The file
  `probes/audit_v1.2/upper/valid_without_liveness.lean` proves that a system
  with a configuration without any privileged processor satisfies it.
- `upper_bound_small` and `upper_bound_cert` state that some system with the
  given state product satisfies `valid`. They do not state the number of
  processors. `M_4_upper` and `M_4_lower` do.
- M_n is not defined in Lean.
- The finite checks use `native_decide`. The theorems depend on the axioms
  `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`
  and `Quot.sound`.

The theorems of `LeanMn` therefore state properties (2) to (6) for the
systems with 4 ≤ n ≤ 8 and for the ternary-strip systems with 4 ≤ n ≤ 10.
The theorem `M_4_lower` gives M_4 ≥ 24 and does not depend on the missing
clause: every valid system satisfies `valid`. `lean/KNOWN_ISSUES.md` lists
the limits of this development and the comments in its sources that are
wrong. `probes/audit_v1.2/upper/README.md` gives the commands and the stored
outputs.

**Python.** `docs/verify_witnesses.py` checks the five stored systems of
v1.0 (a system on (2,2,2,4) and the systems at n = 5, ..., 8).
`probes/satlab/verify_new_witnesses.py` checks the systems at n = 9 and
n = 10 with that verifier and with a second one, and
`probes/audit_v1.2/upper/verify_all_witness_json.py` applies both to the 22
files of `witnesses/`. Each verifier accepts a system with a good set that is
one directed cycle. The routine `verify_system` of `docs/verifier.py` tests
properties (1) to (5) and does not test property (6) separately;
connectedness holds for the single cycle that it returns.

**The search procedure of Appendix B of the paper (`app:exhaust`).** The coverage manifest
`probes/exhaustive_search/coverage_manifest.json` records the search space
only: the multisets and the orderings with product below the v1.0 values, for
n = 3, ..., 9. It reproduces bit for bit (overall `manifest_hash` =
`f684ed53216a0d7f`, the truncated SHA-256 over the manifest payload computed
by `generate_manifest.py`; the file's own SHA-256 depends on JSON whitespace
and is not the stability check). The manifest holds no search result.
Rejection certificates are stored for three inputs: n = 3, where no state
vector lies below the target; (2,2,2,2) at n = 4; and (2,2,2,2,2) at n = 5.
The procedure was not run on any other state vector, and no lower bound of
the paper rests on it. The lower bounds at n = 5 and n = 6 come from
`thm:four-binaries` and from the SAT searches of the table above.

Not every probe under `probes/` is runnable standalone. Some reference
intermediate data produced by sibling probes, and a small number
originally imported from external research projects. Affected files
carry an in-file note. The full set is shipped as a research record,
not as a product.

## Reproducing the results

### Python version

Python 3.11 or newer (tested on 3.13.2). These checks use the standard
library only, with no `pip install`: `docs/verifier.py`,
`docs/verify_witnesses.py`, `probes/satlab/verify_new_witnesses.py`, the
scripts under `probes/audit_v1.2/four_binaries/` and the scripts under
`probes/exhaustive_search/`.
`probes/satlab/verify_small_n_lower_bounds.py` and
`probes/satlab/verify_n6_lower_bound.py` also need the SAT solver `kissat`
(version 4.x) on `PATH`.

The exploratory probes under `probes/`, the SMT-based scripts under
`docs/axisc/` + `docs/m5rel/`, and the circulation-LP drivers under
`probes/topo_revival/` and `docs/axisc/` import `numpy`, `scipy`,
`z3-solver`, or `more-itertools`. Pin them all at once with:

```bash
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
```

The pins in `requirements.txt` are exact. With them the LP verdicts of the
detector corpus reproduce on all 97 records. The particular optimal solution
that the LP solver returns is not fixed by the pins: in a rerun the edge types
in its support differed from the stored run on one of the 29 records of the
corpus table of the companion note (`probes/audit_v1.2/detectors/lp_resolve.out`).

`docs/topo_revival/farkas_verify.py` and `docs/topo_revival/exact_check.py`
need the standard library only. `farkas_verify.py` re-checks the stored
topological orders of the 14 LP-infeasible corpus records. `exact_check.py`
checks a file of LP solutions; no such file is stored and no driver calls the
script, and the LP-feasible verdicts are confirmed instead by the directed
cycles in `probes/audit_v1.2/detectors/lp_certificates.json`.

### Check the systems at n = 9 and n = 10

```bash
python3 probes/satlab/verify_new_witnesses.py
```

Standard library only; 4 s. For each of
`witnesses/witness_n9_p7776.json` and `witnesses/witness_n10_p23328.json`
the script checks that the rule tables are total and in range, runs the
verifier `docs/verify_witnesses.py` and the independent graph verifier
`sat_valid_system.verify`, and prints the product, the good-cycle length and
the firings per site. It also checks that the sink kernel of the forced-NG
digraph (the Axis C detector of the companion note) is empty on both good cycles. It exits
with status 0 only if every check passes and the values equal those in the
paper: product 7776, cycle length 64 and firings [2,6,14,16,6,6,7,5,2] at
n = 9; product 23328, cycle length 71 and firings [2,6,14,16,6,6,9,7,3,2] at
n = 10.

### Re-run the complete SAT searches at n = 4, 5 and 6

```bash
python3 probes/satlab/verify_small_n_lower_bounds.py
python3 probes/satlab/verify_n6_lower_bound.py --list
```

Both need `kissat` on `PATH` for the solver runs; the scripts say so and stop
if it is missing. The first runs the formula of the paper's SAT-encoding
appendix at full rank width on (2,2,2,2) and on the six classes of state
vectors with product below 96 at n = 5, and it exits with status 0 only if
all seven are UNSATISFIABLE (62 s). The second, with `--list`, recomputes the
list of the 22 classes at n = 6, marks the 11 that have four cyclically
consecutive binary processors, and prints the stored result of each of the
other 11; without `--list` it repeats the 11 runs (solver times between 7.5 s
and 4302.3 s in the stored runs, 14418.2 s in all, in
`probes/satlab/results/results_lb_n6_below_288.jsonl`). A run without
`--list` appends its rows to `probes/satlab/results/results_lb_n6_local.jsonl`
(or to the file given by `--out`) and leaves the stored rows unchanged. The
stored rows do not record the solver. The job script is not in the release. By its description in `probes/satlab/results/README.md` the job built kissat from the release tag `rel-4.0.4`; the first line of the stored output `probes/satlab/results/results_lb_n6_below_288.log` gives the path of the solver that the job built and shows that the job ran 32 solver processes in parallel, so that the solve times are times of single instances on a shared host. No stored output records the version of the solver.
`probes/satlab/README.md` describes the encoding and the seeded searches.

### Rebuild the paper

Requires a TeX Live (or equivalent) distribution with `pdflatex` and
`bibtex`. Takes ~1–2 minutes.

```bash
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
pdflatex detector_note && bibtex detector_note && pdflatex detector_note && pdflatex detector_note
```

The second line builds the companion note. The note cites the results of the
paper by number through the `\mainlabel` lines of its preamble; after a change
of `main.tex` that renumbers a statement, correct these lines from `main.aux`.

### Build the Mathlib development `LeanMn`

Requires [elan](https://github.com/leanprover/elan) (Lean version manager).
The toolchain is pinned to `leanprover/lean4:v4.28.0` by
`lean/lean-toolchain`; `elan` will download it on first use.

```bash
cd lean
lake exe cache get    # download prebuilt Mathlib .olean cache (~5 GB)
lake build LeanMn     # compile this project on top
```

The target must be named. `lean/lakefile.lean` declares no default target,
and a bare `lake build` prints `Build completed successfully (0 jobs)` and
checks nothing.

**Do not skip `lake exe cache get`** unless you want to
recompile all of Mathlib from source. With the cache, first-time build
takes roughly **25–55 minutes end-to-end** (cache download ~10–20 min,
project build ~10–30 min). Without the cache,
Mathlib rebuilds from source and the total is 1.5–4 hours depending
on your CPU. These times are estimates from v1.0 and were not measured
again. The modules of `LeanMn` contain 90 uses of `native_decide`.

Subsequent builds reuse `.lake/build/` and take seconds to a few
minutes unless you touch a heavily-imported file.

**Dependencies** are pinned by `lake-manifest.json`: Mathlib v4.28.0,
plus batteries, aesop, Qq, proofwidgets, plausible, importGraph, Cli,
LeanSearchClient. No manual dep management required.

This command builds the module `LeanMn` and its imports. It checks the
theorems that the paper cites from this development, and its modules contain
no `sorry`. [Scope](#scope) says what the theorems state: the predicate
`LeanMn.valid` has no liveness clause, and two of the statements do not fix
the number of processors. These modules cover:

- `M_4_eq_24` (`SmallN/Theorem.lean`, `LowerBound/SmallN/LB2222.lean`): no
  system on four processors with product below 24 satisfies `valid`, which
  gives M_4 ≥ 24; and some system on four processors with product 24
  satisfies `valid`.
- `upper_bound_small` (product 32·3^(n-4), n = 5, ..., 8) and
  `upper_bound_cert` (product 4·3^(n-2), n = 4, ..., 10): some system with
  that product satisfies `valid`. The CUP-2 chain is in `UpperBound/`,
  `SmallN/Cup2Convergence.lean`, `Cycle.lean` and `Tables.lean`.
- Lower-bound infrastructure (`LowerBound/CycleTypes.lean`,
  `FireCountNe.lean`, `GoodCycleBasics.lean`, the `EntryConflict/`
  tree, and the SK modules `Forcing`, `SinkKernel`, `PartialDet` and
  `SlabCounting`, which contain no `sorry`).

#### The research tree (v1.0 lower-bound program)

The sink-kernel lower-bound program of v1.0 is collected under
`LeanMn.Research`. It is preserved as released:

```bash
cd lean
lake build LeanMn.Research   # after lake exe cache get + lake build LeanMn
```

Incremental on top of the build of `LeanMn`; adds a few minutes.
It compiles with **5 `declaration uses sorry` warnings**:

- `LowerBound/SK/HammingTube.lean`: `peelTube_nonempty_small_n` and
  `peelTube_nonempty_large_n`
- `LowerBound/SK/EdgeMajorityB2.lean`: `edge_majority_of_sub_threshold` and
  `sk_nonempty_of_sub_threshold`
- `LowerBound/SK/SlabCountingRing.lean`: `targetTripleOfStep_injective`

Three of the five concern n ≥ 9: `peelTube_nonempty_large_n`, with the
threshold 4·3^(n-2), and the two statements of `EdgeMajorityB2.lean`, whose
sub-threshold hypothesis is a placeholder. The n = 9 system
has product 7776, below 4·3^7, and an empty sink kernel. It refutes these
three statements and the declarations derived from them
(`sk_nonempty_large_n`, `M_n_lower_clouds_large_n`).
The statement of `peelTube_nonempty_small_n` (n = 5, ..., 8) is false as
well: it fails at n = 6 and at n = 7 on the cycles of
`probes/audit_v1.2/detectors/tsided_counterexamples.json`
(`lean/KNOWN_ISSUES.md`, point 9). This refutation compares a computation
with the Lean definitions as read in the sources, and no Lean check of it was
run. `targetTripleOfStep_injective` is neither proved nor refuted. No theorem
that `lake build LeanMn` checks depends on the research tree.

### Re-run the Python verifiers

Pure Python, stdlib-only, no external package installs required. Both
commands run in a few seconds.

```bash
python3 docs/verify_witnesses.py
python3 docs/verifier.py
```

`docs/verify_witnesses.py` checks the five stored systems of v1.0: n = 4 at
product 32, and n = 5, 6, 7, 8 at products 96, 288, 864, 2592. It prints the
labels `n=4, product 32 (system on (2,2,2,4))`, `n=5, M_5=96`, `n=6, M_6=288`,
`n=7, M_7 <= 864` and `n=8, M_8 <= 2592`. The labels of v1.0 (`M_4=32`,
`M_7=864`, `M_8=2592`) were corrected for v1.2; the verifier function and the
rule tables are those of v1.0. Its main program
does not check the system on (2,2,2,3) behind M_4 ≤ 24 (`witness_n4opt` in
the same file); the parity runner below checks that system.

`docs/verifier.py` is the general verifier (`verify_system`) that the probes
import. Run directly, it checks Dijkstra's solutions 1 and 3 at small n and
a Gray-code system at n = 3 (valid). It also builds a rule table from the
4-bit Gray code at n = 4 and rejects it. That table is not the system of the
seminar notes of 1985, whose 16 configurations form two cycles of 8; for that
system see `probes/audit_v1.2/upper/gray_two_cycles_n4.py`.

### Check the Lean rule tables of `LeanMn` against the Python witnesses

```bash
cd docs/parity && python3 parity_runner.py
```

Standard library only; 1 s. The runner compares the rule tables in
the Lean source with the Python copies, for the six systems at n = 4, ..., 8
and for CUP-2. It runs `verify_system` on both copies and checks that the
verifier rejects one mutant per system. It exits with status 0 when every
step passes. `docs/parity/parity_runner_README.md` describes the steps and
the report. The runner does not examine the predicate `LeanMn.valid`.

### Checks added for v1.2

`probes/audit_v1.2/README.md` lists the commands of the six subdirectories
and says which of them were run again on 2026-11-30:

- `models/`: the counts of configurations with exactly one privileged
  processor against the configurations of the good cycle, and Dijkstra's
  four-state solution written as a system on the ring (2,4,...,4,2), which
  satisfies the six properties for n = 3, ..., 6.
- `upper/`: the statements and axioms of the `LeanMn` theorems, the example
  that shows that `LeanMn.valid` has no liveness clause, the reruns of the
  ternary-strip systems (CLB) for n = 5, ..., 16 and of the family
  (2,3,...,3) for n = 3, ..., 13, and the two-cycle system on (2,2,2,2).
- `detectors/`: a reference implementation of both detectors written from
  the definitions printed in the companion note, the cycles of the 97 corpus records
  (the corpus files store verdicts and statistics, not cycles), the
  candidate cycles with an acyclic lifted-defect graph at n = 6 and n = 7
  (`tsided_counterexamples.json`), and the scripts with their outputs.
- `landscape/`: the table of cycle-level quantities and the numbers of the
  section on approaches that failed (both in the companion note), and the
  all-binary state vectors.
- `encoding/`: the tests of the SAT encoding against a brute-force
  enumeration at n = 3, a second solver, and the encodings of the relaxed
  model.
- `four_binaries/`: the two computations that check the proof of
  `thm:four-binaries`.

### Appendix B: the search-space manifest and the stored rejection certificates

Stdlib-only and deterministic.

```bash
python3 probes/exhaustive_search/driver.py --summary-only                  # prints the C1 + C2 counts; writes nothing
python3 probes/exhaustive_search/generate_manifest.py                      # rewrites coverage_manifest.json with the same bytes
python3 probes/exhaustive_search/driver.py --replay artifacts/rejections/  # re-verifies the stored certificates
```

Do not run `driver.py` without a flag. That starts the full search for
n = 3, ..., 9, which has never completed, and it overwrites the files under
`artifacts/rejections/`.

The manifest lists the multisets with product below the v1.0 values
8, 24, 96, 288, 864, 2592, 8748 for n = 3, ..., 9 (0, 1, 5, 12, 27, 59, 147
multisets) and one ordering per class under rotation and reflection
(0, 1, 6, 22, 77, 343, 2085 classes). The value 8748 at n = 9 is the
retracted value of v1.0. The summary labels the seven numbers accordingly:
`M_n=` for n = 3, ..., 6, `reference product B_n (upper bound on M_n)=` for
n = 7 and n = 8, and `ternary-strip product (not M_9)=` for n = 9. The
labels were corrected on 2026-11-30; the numbers and the hashes are
unchanged. The `manifest_hash` field inside
`coverage_manifest.json` reproduces bit-for-bit to `f684ed53216a0d7f`
(truncated SHA-256 over the C1 + C2 payload). The fields of the manifest for
candidate cycles, rejections and wall clock hold the string
`pending_full_search`.

The per-certificate rejection stream (C3 + C4 + C5) exists for three inputs:

| n | state vector | candidate cycles | certificates | file |
|---|---|---|---|---|
| 3 | none below 8 | 0 | 0 | `artifacts/rejections/n3/index.json` |
| 4 | (2,2,2,2) | 16 | 4096 | `artifacts/rejections/n4/ms-16-2-2-2-2.jsonl` |
| 5 | (2,2,2,2,2) | 32 | 32768 | `artifacts/rejections/n5/ms-32-2-2-2-2-2.jsonl` |

`artifacts/rejections/summary.json` and the `index.json` files hold counts
for these inputs only. No count and no stream is stored for the other five
classes at n = 5 or for any class at n ≥ 6. The compiled C worker runs the
search on one ordering at a time:

```bash
cd probes/exhaustive_search && make
./exhaustive --n N --ms <sorted> --orient <orient> > out.jsonl
python3 driver.py --replay out.jsonl
```

No completed run of the worker on any other ordering is recorded; its
running time and output size on them are not known. The search also caps the
length of a candidate cycle at max(3n, 2P/n), where P is the product; a run
is therefore complete only for cycles within that cap. See
`probes/exhaustive_search/REJECTION_STREAM.md` for the certificate schema.

### Re-run a probe

Every `.py` under `probes/` is a research probe. Most reference
repo-relative paths (e.g. `./probes/...`) and expect to be run from the
repository root:

```bash
python3 probes/<probe-name>.py
```

See the per-probe exploration-log memos under `probes/*.md` for
interpretation. Probes under `probes/branch_b_bypass/` and
`probes/sk_*_out/` are session-specific research artifacts: some are
self-contained, others depend on intermediate data generated by sibling
probes. The companion note's appendix of failed approaches names the stored
result file behind each number that it quotes, and it marks the
statements that rest on the project memo alone.

#### GPT-agent probe lineage

`probes/gpt/` collects a parallel GPT-agent probe lineage (66 scripts
plus 14 pytest regression tests under `probes/gpt/tests/`). These were
produced by a second agent running against the same problem statement;
the dual-agent methodology is documented in `docs/ra_le_workflow.md`.

```bash
python3 probes/gpt/<probe-name>.py
python3 -m unittest probes.gpt.tests.test_<probe-name>
```

The pytest suite is the only regression-test coverage in this artifact.
The Claude-agent lineage was validated against paper-cited witnesses
via `docs/verifier.py` rather than unit tests. A handful of GPT-lineage
tests invoke an external `src_comp_ver/` verifier that is not shipped
in this artifact.

### Note on runtime scope

Not every probe in this repository is runnable standalone. Some
originally depended on data or tools outside this artifact (e.g.
`probes/brainstorm_parity.py` references an external generator that is
not included). Affected files carry an in-file note.
The full set is shipped for research-record transparency, not because
every probe is reproducible in isolation.

## Contact

Keston Aquino-Michaels, <kestonamichaels@gmail.com>.

The single best form of referee feedback is a reproducibility issue
on any row of `REVIEWER.md`. Please quote the command you ran, the
expected output per that file, and the actual output.

## License

- Code and data (`probes/`, `docs/`, `lean/`, `lean-counterexample/`, `witnesses/`) and repository infrastructure: [MIT](LICENSE)
- Paper (`paper/`): [CC BY 4.0](paper/LICENSE)

## Citation

See `CITATION.cff`. The concept DOI 10.5281/zenodo.19744462 resolves to the
latest version; the DOI of the v1.2 record is 10.5281/zenodo.24691249.
