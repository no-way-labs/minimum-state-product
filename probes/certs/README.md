# Certificates for M_4 >= 24 and M_5 >= 96

**Claim.** No valid system exists on the state vector (2,2,2,2), and none exists on a
vector of length 5 with product below 96. Up to rotation and reflection of the ring, the
vectors of length 5 are (2,2,2,2,2), (2,2,2,2,3), (2,2,2,2,4), (2,2,2,3,3), (2,2,3,2,3)
and (2,2,2,2,5). The definition of a valid system is at the top of `defcheck.py`.

**Status.** For each of the seven classes, kissat 4.0.4 and CaDiCaL 3.1.0 report the
CNF formula of the encoder `probes/satlab/sat_valid_system.py` unsatisfiable, and the
kissat DRAT proof passes `drat_fwd.c`, a forward checker written for this directory. For
six classes the CaDiCaL LRAT proof passes the LRAT checker of the Lean 4 standard
library, whose soundness is proved in Lean. For (2,2,2,2,5) the CaDiCaL LRAT proof
(673 MB) was produced and its Lean check has not been run, because the check needs an
estimated 7.5 GB of memory and this work was limited to 1 GB per process. A second
encoding (`valid2.py`) gives the same seven answers, with Lean-checked proofs for the
same six classes.

## One command

    python3 probes/certs/make_certs.py

Run it from the root of the repository. The encoder is read from `probes/satlab/`; the
environment variable `SATLAB_DIR` names another location. The command needs kissat 4.0.4 and cadical 3.1.0 (Homebrew), the Lean toolchain
`leanprover/lean4:v4.36.0` (elan), a C compiler and Python 3. It rebuilds the 14 CNF
files, runs both solvers with proof output, checks the proofs as described below, runs
four negative controls, and rewrites `certificates.json`, `CERTIFICATES.md`,
`SHA256SUMS` and `.gitignore`. The run recorded here took 4 min 56 s on an Apple M3, one
process at a time, and its largest child process used 845 MB. Exit status 0 means that
every item is certified. Exit status 1 means that no check failed and a Lean check was
not run; this is the current outcome, because of (2,2,2,2,5). Exit status 2 means that a
solver answered SATISFIABLE, a checker rejected a proof, or a negative control was
accepted.

## What was proved, by which tool, and how it was checked

"enc1" is the CNF of `sat_valid_system.build_cnf` at full rank width with root site 0.
"enc2" is the CNF of `valid2.encode` with `--root zero --acyc tc`. Times are CPU seconds
of the recorded run. Byte counts and sha256 values are in `CERTIFICATES.md`.

| class | formula (variables, clauses) | solver | proof | checker | result | solver s | checker s |
|---|---|---|---|---|---|---|---|
| (2,2,2,2) | enc1 (388, 1113) | kissat 4.0.4 | binary DRAT, 14 kB | drat_fwd | VERIFIED | 0.02 | 0.00 |
| (2,2,2,2) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 41 kB | Lean LRAT check | VERIFIED | 0.01 | 0.33 |
| (2,2,2,2) | enc2 (352, 1285) | CaDiCaL 3.1.0 | binary LRAT, 35 kB | Lean LRAT check | VERIFIED | 0.01 | 0.33 |
| (2,2,2,2,2) | enc1 (1052, 3280) | kissat 4.0.4 | binary DRAT, 92 kB | drat_fwd | VERIFIED | 0.04 | 0.02 |
| (2,2,2,2,2) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 403 kB | Lean LRAT check | VERIFIED | 0.04 | 0.39 |
| (2,2,2,2,2) | enc2 (1224, 5830) | CaDiCaL 3.1.0 | binary LRAT, 23 kB | Lean LRAT check | VERIFIED | 0.01 | 0.42 |
| (2,2,2,2,3) | enc1 (2150, 6655) | kissat 4.0.4 | binary DRAT, 461 kB | drat_fwd | VERIFIED | 0.14 | 0.08 |
| (2,2,2,2,3) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 1.0 MB | Lean LRAT check | VERIFIED | 0.10 | 0.48 |
| (2,2,2,2,3) | enc2 (2668, 15030) | CaDiCaL 3.1.0 | binary LRAT, 287 kB | Lean LRAT check | VERIFIED | 0.06 | 0.63 |
| (2,2,2,2,4) | enc1 (3261, 10269) | kissat 4.0.4 | binary DRAT, 5.2 MB | drat_fwd | VERIFIED | 1.16 | 1.05 |
| (2,2,2,2,4) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 11.5 MB | Lean LRAT check | VERIFIED | 1.17 | 0.94 |
| (2,2,2,2,4) | enc2 (4656, 30454) | CaDiCaL 3.1.0 | binary LRAT, 10.7 MB | Lean LRAT check | VERIFIED | 2.03 | 1.39 |
| (2,2,2,3,3) | enc1 (4234, 13032) | kissat 4.0.4 | binary DRAT, 8.9 MB | drat_fwd | VERIFIED | 2.00 | 1.79 |
| (2,2,2,3,3) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 22.8 MB | Lean LRAT check | VERIFIED | 2.35 | 1.35 |
| (2,2,2,3,3) | enc2 (5828, 38310) | CaDiCaL 3.1.0 | binary LRAT, 25.1 MB | Lean LRAT check | VERIFIED | 4.76 | 2.35 |
| (2,2,3,2,3) | enc1 (4218, 13004) | kissat 4.0.4 | binary DRAT, 2.7 MB | drat_fwd | VERIFIED | 0.68 | 0.60 |
| (2,2,3,2,3) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 6.0 MB | Lean LRAT check | VERIFIED | 0.67 | 0.86 |
| (2,2,3,2,3) | enc2 (5802, 38262) | CaDiCaL 3.1.0 | binary LRAT, 5.4 MB | Lean LRAT check | VERIFIED | 1.50 | 1.48 |
| (2,2,2,2,5) | enc1 (5284, 16495) | kissat 4.0.4 | binary DRAT, 235 MB | drat_fwd | VERIFIED | 61.84 | 76.22 |
| (2,2,2,2,5) | enc1 | CaDiCaL 3.1.0 | binary LRAT, 673 MB | Lean LRAT check | not run | 94.93 | |
| (2,2,2,2,5) | enc2 (7196, 53666) | CaDiCaL 3.1.0 | binary LRAT, 122 MB | Lean LRAT check | not run | 26.79 | |

### Proofs that are not in the repository

The repository holds the proof files of at most 30 MB. The three proofs for (2,2,2,2,5)
are larger and are listed in `.gitignore`. Their sizes and sha256 values, as recorded in
`certificates.json` and `SHA256SUMS`:

| file | bytes | sha256 |
|---|---|---|
| `proofs/enc1_2_2_2_2_5.kissat.drat` | 234908885 | `80ef1d79794195592707299415743019714ab823b1c9c651cffcd946fc671f45` |
| `proofs/enc1_2_2_2_2_5.cadical.lrat` | 672510009 | `71a515a05cac0867581b8df859553bf070ac1286433894ce3784769ed9c5f5a5` |
| `proofs/enc2_2_2_2_2_5_zero_tc.cadical.lrat` | 121547184 | `a55f0c7093eaa1a74e9aa5751dadda1f6a47fd7fac825658fa8ec25e2e20f0e2` |

This command regenerates the three files, checks the DRAT proof with `drat_fwd`, and
keeps the records of the other classes:

    python3 probes/certs/make_certs.py --vectors 2,2,2,2,5 --merge

Compare the sha256 values of the regenerated files with the table. A rerun of the
command on (2,2,2,2) and (2,2,2,2,2) reproduced the stored proofs byte for byte.

### The Lean LRAT check

`check_lrat.lean` reads the DIMACS file, parses the LRAT file with the parser of the Lean
standard library, renumbers and trims the proof with
`Lean.Meta.Tactic.BVDecide.LRAT.trim`, and calls `Std.Tactic.BVDecide.LRAT.check`. The
theorem `Std.Tactic.BVDecide.LRAT.check_sound` states that `check proof cnf = true`
implies `cnf.Unsat`. The parser and the trimmer need no trust, because `check` receives
their output together with the formula. The trusted parts are the Lean compiler and the
DIMACS reader of `check_lrat.lean`. As a guard on the reader, `make_certs.py` compares
the clause count, the literal count and a checksum of the integer tokens that the reader
reports with its own values for the same file.

The check holds the proof in memory. Its resident set size was 556 MB for a 41 kB proof
and 674 MB for an 11.5 MB proof, which is 10.3 MB per MB of proof. The script therefore
runs it only on proofs up to `--lean-max-bytes` (30 MB), and it caps that option at
40 MB unless the environment variable `CERTS_ALLOW_LARGE_LEAN` is set.

### (2,2,2,2,5)

By the slope above, the Lean check of the two proofs for (2,2,2,2,5) needs an estimated
7.5 GB (enc1) and 1.8 GB (enc2). With that memory available, this command runs both
checks and records them; it has not been run:

    CERTS_ALLOW_LARGE_LEAN=1 python3 probes/certs/make_certs.py --vectors 2,2,2,2,5 --merge --lean-max-bytes 700000000

With `--only enc2 --lean-max-bytes 130000000` it runs the enc2 check alone.

The stage `--stages cases` replaces one large check by many small ones. It takes clauses
(l_1 or ... or l_q) of the formula F and certifies the formulas F + unit clause l_j
separately; a satisfying assignment of F satisfies one l_j, and F is therefore
unsatisfiable if all cases are. Under a 13-minute budget this stage did not finish for
(2,2,2,2,5). For enc1, 168 cases were verified and 81 were not run. For enc2, 52 cases
were verified and 5 were not run, and no case was rejected in either run. The per-case
records are in `results/cases_2_2_2_2_5.json`.

### The DRAT check

No established DRAT or LRAT checker was available: `drat-trim`, `dpr-trim`, `cake_lpr`,
`lrat-check` and `gratchk` are not installed, and Homebrew has no formula for any of
them. `drat_fwd.c` (463 lines) checks each lemma of a binary DRAT proof in proof order:
first RUP by unit propagation, then RAT on the first literal. Its header comment states
the rules and the soundness argument. The kissat proofs contain lemmas that are RAT and
not RUP (2,176 of 2,808,528 for (2,2,2,2,5)), and every lemma passed.

### Negative controls

`make_certs.py` gives each checker two inputs that it must reject: the proof of (2,2,2,2)
paired with the CNF of (2,2,2,2,2), and the first two thirds of the proof of
(2,2,2,2,2). Each checker rejected both inputs.

## The second decision procedure and the explicit search

`valid2.py` (M2) is a CNF encoding written from the definition, solved with CaDiCaL. It
differs from the first encoding (M1) in four ways. Acyclicity is a transitive-closure
relation (`--acyc tc`) or a unary rank (`--acyc unary`), where M1 uses a binary rank. The
root of the cycle is an existentially chosen configuration (`--root free` or `min`),
where M1 normalises it. The rule tables have no variable for "stay". Configurations are
indexed with site 0 as the least significant digit. The docstring of `valid2.py` gives
the clauses and the proofs of soundness and completeness.

`exsearch.c` (M3) uses no SAT solver. It searches depth-first over the rule entries and
cuts a branch when the edges already fixed contain two directed cycles, a sink, a cycle
configuration with two outgoing edges, or a cycle on which some site never fires. Each
total assignment is checked by separate code (strongly connected components).

Symmetry assumptions:

| implementation | assumption | justification |
|---|---|---|
| all three | one vector per class under rotation and reflection | Renumbering the sites by a rotation or a reflection, with left and right exchanged for a reflection, is an isomorphism of configuration graphs that preserves the firing site of each edge. |
| M1; M2 with `--root zero`; M3 with `--base` | some valid system has 0^n on its cycle | Renaming the states of each site by a bijection is such an isomorphism too. Choose the bijections that send one cycle configuration to 0^n. |
| M1; M2 with `--pin` | in addition, site 0 fires at 0^n and moves to 1 | By fairness, site 0 fires at some cycle configuration. Send that configuration to 0^n and the new value of site 0 to 1. |
| M2 with `--root free` or `min`; M3 without `--base` | none | `min` takes the cycle configuration of least index as the root. |

## Cross-validation

`crossval.py` runs the comparisons and writes `results/*.json`; for example,
`python3 probes/certs/crossval.py controls` repeats the controls in about a minute. `defcheck.py` checks
every returned system against the definition on the explicit configuration graph, with
two unrelated cycle counts.

- **Controls** (`controls.json`). (2,2,2), (2,2,2,3) and (2,2,2,3,4) are satisfiable and
  (2,2,2,2) is unsatisfiable in M1, in five variants of M2 and in M3. The plain M3 search
  reached its 60 s limit on (2,2,2,3,4); with `--base` it returned a valid system.
- **Table** (`table.json`). The 8 classes with n = 3 and product at most 27 are
  satisfiable. Of the 5 classes with n = 4 and product at most 36, (2,2,2,2) is
  unsatisfiable and the other four are satisfiable. M1, five variants of M2 and two
  variants of M3 agree on all 13 classes.
- **Exact sets** (`truth.json`). Among the 16,777,216 rule families on (2,2,2), M3
  without pruning finds 1,196 valid systems. The pruned search returns the same set, and
  M2 with `--root free` and `--root min` has the same set of models. Of these systems,
  900 have 0^n on the cycle, which is the model set of M2 with `--root zero` and of M3
  with `--base`. In 300 of them site 0 fires at 0^n, which is the model set of M1.
  (2,2,3) has 36,886,980 valid systems, and its exact comparison was dropped; the
  sampled checks of a first run are in `truth_first_run_excerpt.txt`.
- **Restricted instances** (`fuzz.json`). On 300 instances with randomly fixed rule
  entries over 8 satisfiable vectors, M1, M2 (`--root zero --pin`) and M3 (`--base`)
  agree: 218 satisfiable, 82 unsatisfiable.
- **Rotation and reflection** (`dihedral.json`). M2 with `--root min` decides the 23
  ordered vectors with n = 3 and product at most 27 and the 15 ordered vectors with n = 4
  and product at most 36. The answer is constant on each of the 13 classes. All 435
  rotated, reflected and relabelled images of the 37 witnesses are valid, and the 8,700
  images of one-entry mutants keep the verdict of the mutant.
- **The seven classes with the other methods** (`exsearch_small.txt`,
  `exsearch_n5_first_run.txt`, `bench_m2_variants_small.txt`,
  `bench_m2_variants_first_run.txt`). M3 without `--base` refutes (2,2,2,2) in 21,152
  nodes, (2,2,2,2,2) in 139,895 nodes and (2,2,2,2,3) in 37,690,157 nodes (103 s). It
  reached its 150 s limit on (2,2,2,2,4), (2,2,2,3,3) and (2,2,3,2,3), and with `--base`
  it refutes each of these three in at most 5.0 s. M2 refutes the five classes with
  product at most 72 with `--root min` and with `--root zero`, in both acyclicity
  variants, in at most 147.7 s. On (2,2,2,2,5), M2 was run with `--root zero --acyc tc`
  only (26.79 s, table above), and M3 was not run.

## Statement for the paper

For each of the seven classes, the CNF formula of our encoder is reported unsatisfiable
by kissat 4.0.4 and by CaDiCaL 3.1.0, and the kissat DRAT proof passes a forward DRAT
checker written for this purpose. For the six classes (2,2,2,2), (2,2,2,2,2),
(2,2,2,2,3), (2,2,2,2,4), (2,2,2,3,3) and (2,2,3,2,3), the CaDiCaL LRAT proof was in
addition checked with the LRAT checker of the Lean 4 standard library (Lean 4.36.0),
whose soundness is proved in Lean. For (2,2,2,2,5) the LRAT proof (673 MB) was produced,
and its check with the Lean checker has not been run. A second encoding, which imports no code of the first,
gives the same seven answers, with Lean-checked LRAT proofs for the same six
classes.

## Files

| file | content |
|---|---|
| `make_certs.py` | the one command |
| `check_lrat.lean` | driver for the Lean LRAT check |
| `drat_fwd.c` | forward DRAT checker |
| `valid2.py` | second decision procedure (M2) |
| `exsearch.c` | explicit search (M3) |
| `defcheck.py` | check of a system against the definition |
| `crossval.py` | cross-validation driver |
| `cnf/` | 14 CNF files |
| `proofs/` | 6 DRAT and 12 LRAT proofs; the three proofs for (2,2,2,2,5) are listed above |
| `certificates.json`, `CERTIFICATES.md`, `SHA256SUMS` | records of the last run of the command |
| `results/` | cross-validation results and the case records for (2,2,2,2,5) |
