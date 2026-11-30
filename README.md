# Minimum state product for self-stabilizing token rings

[![DOI](https://zenodo.org/badge/1178892429.svg)](https://doi.org/10.5281/zenodo.19744462)

Companion artifact for the paper
**"Minimum State Products on Dijkstra's Token Ring: Small-n Values and
the Upper Bound 32·3^(n-4) through n = 10."**

Zenodo archive DOI for v1.1: [10.5281/zenodo.24667729](https://doi.org/10.5281/zenodo.24667729).
The badge DOI [10.5281/zenodo.19744462](https://doi.org/10.5281/zenodo.19744462)
resolves to the latest version. The superseded v1.0 archive is
[10.5281/zenodo.19744463](https://doi.org/10.5281/zenodo.19744463).

## Correction (v1.1)

This is v1.1 (corrected), dated 2026-11-29. It retracts two parts of v1.0.
The full notice is [`CORRECTION.md`](CORRECTION.md).

1. **M_9 = 8748 and the large-n conjecture are false.** Valid systems exist
   at n = 9 with product 7776 and at n = 10 with product 23328. Two Python
   verifiers and the Lean kernel accept both systems.
2. **M_6 = 288, M_7 = 864 and M_8 = 2592 are upper bounds only.** v1.0 stated
   these values as certificate-backed. The certificates were never generated.

The exact values that stand are M_3 = 8, M_4 = 24 and M_5 = 96. For
n = 6, ..., 10 this release establishes M_n ≤ 32·3^(n-4) and no matching
lower bound.

One command checks the two new systems with the Python standard library:

```bash
python3 probes/satlab/verify_new_witnesses.py
```

Research logs, memos, probe scripts with their stored outputs, data files and
the Lean sources under `lean/` are preserved as released in v1.0. They may
state the retracted claims. `CORRECTION.md` lists the directories.

## What's here

- `CORRECTION.md`: the correction notice for v1.1.
- `paper/`: the paper source (`main.tex`, `references.bib`) and built
  PDF (`main.pdf`).
- `lean/`: the Lean 4 / Mathlib formalization. `lake build` in this
  directory should succeed on the pinned toolchain.
- `lean-counterexample/`: a self-contained Lean 4 project (`TokenRing`, no
  Mathlib) in which the Lean kernel checks that the systems at n = 9 and
  n = 10 are valid.
- `witnesses/`: the rule tables of the two new systems
  (`witness_n9_p7776.json`, `witness_n10_p23328.json`).
- `probes/satlab/`: the SAT encoding and the seeded searches that found the
  two systems, the two verification scripts of this release, and the raw
  solver results. See `probes/satlab/README.md`.
- `probes/`: the full set of Python research probes (~2,100 files,
  ~633k LoC), shipped as a research record. The paper's computational
  statements and its appendix of failed approaches cite scripts from this
  set. The top level collects the primary Claude-agent probe lineage
  (2,050 scripts); `probes/gpt/` collects a parallel GPT-agent lineage
  (80 probes + 14 pytest regression tests). `docs/ra_le_workflow.md`
  describes the dual-agent methodology used to cross-check results.
- `docs/`: the independent Python verifier, research memos, and the
  RA / PA / LE workflow documentation.
- `docs/lean_docs/`: Lean-program findings memos, post-mortems, plans,
  roadmaps, and the per-session audit trail.
- `exploration_logs/`: 30 chronological narrative research logs
  spanning the Python-probe and Lean-formalization sides of the program.
- `corpus.json`, `corpus_canonical.json`, `artifacts/rejections/` and
  `probes/exhaustive_search/coverage_manifest.json`: datasets cited in the
  paper. See the manifest appendix of the paper for the full list.
- `REVIEWER.md`: the map from each theorem, observation and conjecture of
  the paper to one reproduction command.
- `requirements.txt`: pinned Python dependencies (numpy, scipy,
  z3-solver, more-itertools). Only required for the exploratory probes
  that use z3 / scipy.

The volume is deliberate: the results that remain in the paper come from a
much larger exploratory program, and the record of that program is part of
the artifact.

## Start here

1. Read `CORRECTION.md`.
2. Read `paper/main.pdf`.
3. Open `REVIEWER.md`: each theorem, observation, and conjecture in
   the paper is paired with a single reproduction command.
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

**Lean.** The Mathlib formalization in `lean/` has two targets.

- `lake build` (default target `LeanMn`) checks the theorems that the paper
  cites from this project: `M_4_eq_24`, `upper_bound_small` (n = 5, ..., 8)
  and `upper_bound_cert` (n = 4, ..., 10). It compiles **sorry-free** with
  zero `declaration uses sorry` warnings.
- `lake build LeanMn.Research` compiles the sink-kernel lower-bound program
  of v1.0. It builds with 5 `declaration uses sorry` warnings. The n = 9
  system of this release refutes its statements for n ≥ 9 (see
  [The research tree](#the-research-tree-v10-lower-bound-program)).

The project `lean-counterexample/` is separate from `lean/`. It has no
dependencies and carries its own transcription of the validity predicate.

**Python.** `docs/verify_witnesses.py` checks the five stored systems of
v1.0 (n = 4, ..., 8). `probes/satlab/verify_new_witnesses.py` checks the two
systems at n = 9 and n = 10 with that verifier and with a second one.

**Exhaustive search (Appendix C of the paper).** The coverage manifest
`probes/exhaustive_search/coverage_manifest.json` records the search space
only: the multisets and the orderings with product below the v1.0 values, for
n = 3, ..., 9. It reproduces bit for bit (overall `manifest_hash` =
`f684ed53216a0d7f`, the truncated SHA-256 over the manifest payload computed
by `generate_manifest.py`; the file's own SHA-256 depends on JSON whitespace
and is not the stability check). The manifest holds no search result.
Rejection certificates are stored for three inputs: n = 3, where no state
vector lies below the target; (2,2,2,2) at n = 4; and (2,2,2,2,2) at n = 5.
The search was not run on any other state vector, and no lower bound in the
paper rests on it beyond these inputs.

Not every probe under `probes/` is runnable standalone. Some reference
intermediate data produced by sibling probes, and a small number
originally imported from external research projects. Affected files
carry an in-file note. The full set is shipped as a research record,
not as a product.

## Reproducing the results

### Python version

Python 3.11 or newer (tested on 3.13.2). These checks use the standard
library only, with no `pip install`: `docs/verifier.py`,
`docs/verify_witnesses.py`, `probes/satlab/verify_new_witnesses.py` and the
scripts under `probes/exhaustive_search/`.
`probes/satlab/verify_small_n_lower_bounds.py` also needs the SAT solver
`kissat` (version 4.x) on `PATH`.

The exploratory probes under `probes/`, the SMT-based certificates
under `docs/axisc/` + `docs/m5rel/`, the circulation-LP detector under
`docs/topo_revival/`, and `exact_check.py` (the rationalising LP post-
check) import `numpy`, `scipy`, `z3-solver`, or `more-itertools`. Pin
them all at once with:

```bash
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
```

The pins in `requirements.txt` are exact; loosening them breaks the
bit-for-bit reproducibility claim.

### Check the two new systems (n = 9 and n = 10)

```bash
python3 probes/satlab/verify_new_witnesses.py
```

Standard library only; a few seconds. For each of
`witnesses/witness_n9_p7776.json` and `witnesses/witness_n10_p23328.json`
the script checks that the rule tables are total and in range, runs the v1.0
verifier `docs/verify_witnesses.py` and the independent graph verifier
`sat_valid_system.verify`, and prints the product, the good-cycle length and
the firings per site. It also checks that the sink kernel of the forced-NG
digraph (the paper's Axis C detector) is empty on both good cycles. It exits
with status 0 only if every check passes and the values equal those in the
paper: product 7776, cycle length 64 and firings [2,6,14,16,6,6,7,5,2] at
n = 9; product 23328, cycle length 71 and firings [2,6,14,16,6,6,9,7,3,2] at
n = 10.

The Lean kernel checks the same two systems in `lean-counterexample/`:

```bash
cd lean-counterexample
lake build TokenRing.Model
lake build TokenRing.N9Counterexample
lake build TokenRing.N10Counterexample
```

Requires [elan](https://github.com/leanprover/elan). The toolchain is
`leanprover/lean4:v4.28.0`. The project has no dependencies and does not use
Mathlib; there is no cache to download. Each command runs on one thread;
the n = 9 module took 95 s and the n = 10 module 318 s on a laptop. A bare
`lake build` proves the same theorems but checks both systems at once. The
proofs use `decide +kernel`, no `native_decide` and no `sorry`, and they
depend on the axioms `propext` and `Quot.sound` only. The theorems are
`TokenRing.N9.n9_valid`, `TokenRing.N9.M9_le_7776`,
`TokenRing.N10.n10_valid` and `TokenRing.N10.M10_le_23328`. See
`lean-counterexample/README.md`.

### Re-run the complete SAT check at n = 4 and n = 5

```bash
python3 probes/satlab/verify_small_n_lower_bounds.py
```

Requires `kissat` on `PATH`; the script says so and stops if it is missing.
It runs a complete SAT encoding of validity on (2,2,2,2) and on the six
classes of state vectors with product below 96 at n = 5, and it exits with
status 0 only if all seven are UNSATISFIABLE. This is the lower-bound half of
M_4 = 24 and M_5 = 96. The recorded run spent 59 s of solver time on one
core. `probes/satlab/README.md` describes the encoding and the seeded
searches that found the two new systems.

### Rebuild the paper

Requires a TeX Live (or equivalent) distribution with `pdflatex` and
`bibtex`. Takes ~1–2 minutes.

```bash
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

### Build the Lean formalization

Requires [elan](https://github.com/leanprover/elan) (Lean version manager).
The toolchain is pinned to `leanprover/lean4:v4.28.0` by
`lean/lean-toolchain`; `elan` will download it on first use.

```bash
cd lean
lake exe cache get    # download prebuilt Mathlib .olean cache (~5 GB)
lake build            # compile this project on top
```

**Do not skip `lake exe cache get`** unless you want to
recompile all of Mathlib from source. With the cache, first-time build
takes roughly **25–55 minutes end-to-end** (cache download ~10–20 min,
project build ~10–30 min, the latter dominated by 120 `native_decide`
invocations that each fork a C compile + run). Without the cache,
Mathlib rebuilds from source and the total is 1.5–4 hours depending
on your CPU.

Subsequent builds reuse `.lake/build/` and take seconds to a few
minutes unless you touch a heavily-imported file.

**Dependencies** are pinned by `lake-manifest.json`: Mathlib v4.28.0,
plus batteries, aesop, Qq, proofwidgets, plausible, importGraph, Cli,
LeanSearchClient. No manual dep management required.

This command builds `lean_lib LeanMn`, the **proved tree**. It checks the
theorems that the paper cites from this project and compiles
**sorry-free**. The proved tree covers:

- The `M_4 = 24` exact-value theorem (`SmallN/Theorem.lean`,
  `LowerBound/SmallN/LB2222.lean`).
- The upper bounds `upper_bound_small` (M_n ≤ 32·3^(n-4), n = 5, ..., 8)
  and `upper_bound_cert` (M_n ≤ 4·3^(n-2), n = 4, ..., 10), with the CUP-2
  certificate chain (`UpperBound/`, `SmallN/Cup2Convergence.lean`,
  `Cycle.lean`, `Tables.lean`).
- Proved lower-bound infrastructure (`LowerBound/CycleTypes.lean`,
  `FireCountNe.lean`, `GoodCycleBasics.lean`, the `EntryConflict/`
  tree, and the sorry-free SK primitives `Forcing`, `SinkKernel`,
  `PartialDet`, `SlabCounting`).

#### The research tree (v1.0 lower-bound program)

The sink-kernel lower-bound program of v1.0 is collected under
`LeanMn.Research`. It is preserved as released:

```bash
cd lean
lake build LeanMn.Research   # after lake exe cache get + lake build
```

Incremental on top of the proved-tree build; adds a few minutes.
It compiles with **5 `declaration uses sorry` warnings**:

- `LowerBound/SK/HammingTube.lean`: `peelTube_nonempty_small_n` and
  `peelTube_nonempty_large_n`
- `LowerBound/SK/EdgeMajorityB2.lean`: `edge_majority_of_sub_threshold` and
  `sk_nonempty_of_sub_threshold`
- `LowerBound/SK/SlabCountingRing.lean`: `targetTripleOfStep_injective`

Three of the five concern n ≥ 9: `peelTube_nonempty_large_n`, with the
threshold 4·3^(n-2), and the two statements of `EdgeMajorityB2.lean`, whose
sub-threshold hypothesis is a placeholder. The n = 9 system of this release
has product 7776, below 8748, and an empty sink kernel. It refutes these
three statements and the theorems derived from them (`sk_nonempty_large_n`,
`M_n_lower_clouds_large_n`). `peelTube_nonempty_small_n` (n = 5, ..., 8) and
`targetTripleOfStep_injective` are open. No theorem of the proved tree
depends on the research tree.

### Re-run the v1.0 verifiers

Pure Python, stdlib-only, no external package installs required. Both
commands run in a few seconds.

```bash
python3 docs/verify_witnesses.py
python3 docs/verifier.py
```

`docs/verify_witnesses.py` checks the five stored systems of v1.0: n = 4 at
product 32, and n = 5, 6, 7, 8 at products 96, 288, 864, 2592. It prints
labels such as `M_6=288`. A label names the product of the stored system. For
n = 6, 7, 8 that product is an upper bound, and the n = 4 system has product
32 while M_4 = 24. The file is unchanged since v1.0.

`docs/verifier.py` is the general verifier (`verify_system`) that the probes
import. Run directly, it checks Dijkstra's solutions 1 and 3 at small n and
a Gray-code system at n = 3 (valid) and at n = 4 (rejected in this model).

### Appendix C: the search-space manifest and the stored rejection certificates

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
(0, 1, 6, 22, 77, 343, 2085 classes). The `manifest_hash` field inside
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
probes. The paper's appendix of failed approaches indicates the
provenance for each reported result.

#### GPT-agent probe lineage

`probes/gpt/` collects a parallel GPT-agent probe lineage (~90 scripts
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
`probes/brainstorm_parity.py` references an external `paper3_dev_010`
generator that is not included). Affected files carry an in-file note.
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

See `CITATION.cff`. (Zenodo DOI is assigned at archive-mint time.)
