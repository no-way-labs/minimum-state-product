# Reviewer's map: theorems, observations, and conjectures to single reproduction commands

This file is the contract between the paper and the repo. For every
named claim in the paper, the table below gives *one* reproduction
command and the files it touches. A claim is considered reproduced
when its command exits 0 and produces the documented output.

This is the map for v1.1 (corrected). The labels are those of the paper
source and are the same as in v1.0. The statements under
`thm:exact-values`, `thm:non-extension`, `obs:ratio-crossover`,
`conj:ub-allN`, `conj:lb-allN`, `cor:asymptotic`, `conj:tsided` and
`conj:axis-c` changed; `CORRECTION.md` gives the reasons. Commands without
`cd` run from the repository root.

Quick summary of the verification stack:

| Backing | What reproduces it |
|---|---|
| Lean 4 / Mathlib      | `cd lean && lake build`       (0 sorrys at top level) |
| Lean 4 kernel, no Mathlib ($n = 9, 10$) | `cd lean-counterexample && lake build TokenRing.Model && lake build TokenRing.N9Counterexample && lake build TokenRing.N10Counterexample` |
| New systems, Python ($n = 9, 10$) | `python3 probes/satlab/verify_new_witnesses.py` |
| Complete SAT (lower bounds at $n = 4, 5$) | `python3 probes/satlab/verify_small_n_lower_bounds.py`  (needs `kissat`) |
| Appendix C search space (C1 + C2) | `python3 probes/exhaustive_search/driver.py --summary-only`<br>`cd probes/exhaustive_search && python3 multiset_enum.py --all` |
| Appendix C stored rejection certificates | `python3 probes/exhaustive_search/driver.py --replay artifacts/rejections/` |
| Ternary-strip systems (CLB, $n \le 18$) | `cd probes && python3 clb_witness_8748.py`  ($n = 9$)<br>`cd probes && python3 clb_generalize_n.py`  (general) |
| SMT (m5rel / Axis C)  | `python3 docs/m5rel/smt_relaxed_n5_n6.py --ms 2,2,2,2,2 --sym-break`<br>`cd docs/axisc && python3 probe_cycle_smt.py` |
| LP post-check         | `cd docs/topo_revival && python3 exact_check.py --self-test`<br>`cd docs/topo_revival && python3 farkas_verify.py farkas_certificates.json` |

Set up the Python side once:

```
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
```

Set up the Lean side once:

```
cd lean && lake exe cache get
```

Toolchain pins are in `requirements.txt` (Python / z3) and in
`lean/lean-toolchain` + `lean/lakefile.lean` (Lean / Mathlib). The
expected end-state of `cd lean && lake build` is **0 sorrys** at the
shipping surface. The research tree (`LeanMn.Research` umbrella) carries
5 declared sorrys. Three of them are statements for $n \ge 9$ that the
$n = 9$ system of this release refutes (`README.md`, "The research tree").
No shipped claim uses any of the five. The project `lean-counterexample/`
needs no setup beyond `elan`.

---

## Map, paper order

### Section 3: main results

**`thm:exact-values`**: *Exact values of $M_n$ for $n = 3, 4, 5$.*

| $n$ | $M_n$ | Upper bound | Lower bound |
|---|---|---|---|
| 3 | 8 | Gray-code system on $(2,2,2)$ | every state count is at least 2 |
| 4 | 24 | Lean `LeanMn.SmallN.Theorem.M_4_upper` | Lean `LeanMn.SmallN.Theorem.M_4_lower`; complete SAT on $(2,2,2,2)$ |
| 5 | 96 | Lean `LeanMn.UpperBound.Theorem.upper_bound_small` | complete SAT on the six classes of state vectors with product below 96 |

*Reproduction.*

```
cd lean && lake build LeanMn.SmallN.Theorem LeanMn.UpperBound.Theorem
python3 docs/verifier.py                               # prints "n=3, Gray code: VALID"
python3 probes/satlab/verify_small_n_lower_bounds.py   # needs kissat on PATH
```

The SAT script prints one line per state vector. It exits 0 only if
$(2,2,2,2)$ at $n = 4$ and the six vectors $(2,2,2,2,2)$, $(2,2,2,2,3)$,
$(2,2,2,2,4)$, $(2,2,2,3,3)$, $(2,2,3,2,3)$, $(2,2,2,2,5)$ at $n = 5$ are
all UNSATISFIABLE. The rank width is the full one, which makes the encoding
complete. The recorded run is
`probes/satlab/results/results_lb_n3_n4_n5.jsonl`.

The rows $n = 6, 7, 8$ of the v1.0 table are not exact values. They are the
upper bounds of `thm:non-extension`; `conj:lb-allN` gives the status of the
lower bounds. The row $n = 9$ ($M_9 = 8748$) is retracted.

*Appendix C artifacts.* v1.0 presented the exhaustive search of Appendix C
as the lower-bound certificate for $n \in \{5, \ldots, 9\}$. The search was
run on three inputs: $n = 3$ (no state vector below 8), $(2,2,2,2)$ at
$n = 4$ (16 candidate cycles, 4096 rejection certificates) and
$(2,2,2,2,2)$ at $n = 5$ (32 candidate cycles, 32768 rejection
certificates). `artifacts/rejections/` holds these streams, and
`summary.json` and the `index.json` files hold counts for these inputs
only. Nothing is stored for the other five classes at $n = 5$ or for any
class at $n \ge 6$. `probes/exhaustive_search/coverage_manifest.json`
(hash `f684ed53216a0d7f`, cited in the paper) lists the search space: the
multisets and the orderings with product below the v1.0 values. Its fields
for candidate cycles and rejections hold `pending_full_search`.

```
python3 probes/exhaustive_search/driver.py --summary-only                   # C1 + C2 counts; writes nothing
python3 probes/exhaustive_search/driver.py --replay artifacts/rejections/   # re-verifies the stored certificates
```

Do not run `driver.py` without a flag. That starts the full search for
$n = 3, \ldots, 9$ and overwrites the files under `artifacts/rejections/`.
The certificate schema and the worker for a single ordering are described
in `probes/exhaustive_search/REJECTION_STREAM.md`.

---

**`thm:M4-eq-24`**: *$M_4 = 24$ in the connected model.*

Lean: `LeanMn.SmallN.Theorem.M_4_eq_24`, combining
`M_4_upper` (explicit witness) and `M_4_lower` (case analysis).

```
cd lean && lake build LeanMn.SmallN.Theorem
```

The construction witness is `ms = (2, 2, 2, 3)`, product 24.

---

**`thm:upper-bound-small`**: *$M_n \le 32 \cdot 3^{n-4}$ for $n \in \{5, \ldots, 8\}$, Lean-checked.*

Lean: `LeanMn.UpperBound.Theorem.upper_bound_small`.

```
cd lean && lake build LeanMn.UpperBound.Theorem
```

---

**`thm:upper-bound-cert`**: *$M_n \le 4 \cdot 3^{n-2}$ via CUP-2 for $n \in \{4, \ldots, 10\}$, Lean-checked.*

Lean: `LeanMn.UpperBound.Theorem.upper_bound_cert`, which chains
through `LeanMn.SmallN.Cup2Convergence.cup2Converges4` ... `cup2Converges10`.

```
cd lean && lake build LeanMn.UpperBound.Theorem LeanMn.SmallN.Cup2Convergence
```

The Python mirror of the rule tables (for referee sanity-checking) is
`probes/cup2_theorem.py`; the per-$n$ rank tables are emitted by
`probes/gen_cup2_ranks.py`.

---

**`thm:m5rel`**: *$M_5^{\mathrm{rel}} = 96$ in the relaxed-connectedness convention, SMT-certified.*

```
for ms in 2,2,2,2,2 2,2,2,2,3 2,2,2,2,4 2,2,2,3,3 2,2,3,2,3 2,2,2,2,5; do
    python3 docs/m5rel/smt_relaxed_n5_n6.py --ms "$ms" --sym-break --timeout 1800 --quiet
done
python3 docs/m5rel/smt_relaxed_n5_n6.py --ms 2,2,2,3,4 --sym-break --verify --quiet
```

The script takes one state vector per call and needs the z3 pin of
`requirements.txt`. On each of the six vectors of the loop it reports
`unsat` under the relaxed-model encoding. On $(2,2,2,3,4)$, product 96, it
reports `sat` with a system that `relaxed_verifier` accepts.
`docs/m5rel/smt_relaxed_findings.md` records the v1.0 runs, which covered
the five sorted vectors. The sixth class with product below 96, the
ordering $(2,2,3,2,3)$ of $\{2^3, 3^2\}$, was run for v1.1; the addendum
of that memo records the run.

---

**`thm:non-extension`**: *$M_n \le 32 \cdot 3^{n-4}$ for $n \in \{5, \ldots, 10\}$; in particular $M_9 \le 7776$ and $M_{10} \le 23328$.*

The label is kept from v1.0. There the theorem said that no valid system
has product 7776 at $n = 9$; that statement is false.

| $n$ | State vector | Product | Check |
|---|---|---|---|
| 5, 6, 7, 8 | the stored systems of v1.0 | 96, 288, 864, 2592 | Lean `upper_bound_small`; `python3 docs/verify_witnesses.py` |
| 9 | $(2,2,3,4,3,3,3,3,2)$ | 7776 | Lean kernel: `TokenRing.N9.n9_valid`, `TokenRing.N9.M9_le_7776`; two Python verifiers |
| 10 | $(2,2,3,4,3,3,3,3,3,2)$ | 23328 | Lean kernel: `TokenRing.N10.n10_valid`, `TokenRing.N10.M10_le_23328`; two Python verifiers |

```
python3 probes/satlab/verify_new_witnesses.py
cd lean-counterexample && lake build TokenRing.Model && lake build TokenRing.N9Counterexample && lake build TokenRing.N10Counterexample
cd lean && lake build LeanMn.UpperBound.Theorem                # n = 5, ..., 8
```

The Python script needs only the standard library. It runs the v1.0
verifier `docs/verify_witnesses.py` and the independent verifier
`sat_valid_system.verify` on `witnesses/witness_n9_p7776.json` and
`witnesses/witness_n10_p23328.json`. It exits 0 only if both accept both
systems and the printed values are: product 7776, cycle length 64, firings
[2,6,14,16,6,6,7,5,2], 7712 bad configurations and longest bad path 125 at
$n = 9$; product 23328, cycle length 71 and firings
[2,6,14,16,6,6,9,7,3,2] at $n = 10$.

The Lean project `TokenRing` uses `leanprover/lean4:v4.28.0`, no Mathlib
and no dependencies. Its proofs use `decide +kernel`, no `native_decide`
and no `sorry`, and depend on the axioms `propext` and `Quot.sound` only.
Each `lake build` command runs on one thread; the $n = 9$ module took 95 s
and the $n = 10$ module 318 s on a laptop. `lean-counterexample/README.md`
lists the differences between the Lean predicate and the definition in the
paper. `probes/satlab/README.md` gives the search commands that found the
two systems.

---

**`obs:ratio-crossover`**: *The only known ratio of consecutive values is $M_5/M_4 = 4$.*

Arithmetic consequence of `thm:exact-values`. No separate command. v1.0
also stated $M_n/M_{n-1} = 3$ for $n \in \{6, 7, 8\}$ and
$M_9/M_8 = 27/8$. The first is not established, because the values at
$n = 6, 7, 8$ are upper bounds. The second is false: there is no crossover
at $n = 9$.

---

**`conj:ub-allN`**: *For every $n \ge 5$ a valid system with product $32 \cdot 3^{n-4}$ exists on a state vector with multiset $\{2^3, 4, 3^{n-4}\}$.*

Status: Lean-checked for $n \in \{5, \ldots, 8\}$ (`upper_bound_small`)
and Lean kernel-checked for $n = 9, 10$ (`lean-counterexample/`). The
ternary-strip bound $M_n \le 4 \cdot 3^{n-2}$ is weaker. It is
Lean-checked for $n \in \{4, \ldots, 10\}$ via CUP-2
(`thm:upper-bound-cert`) and Python-verified for $n \in \{5, \ldots, 18\}$
via the CLB construction, and it is the best explicit bound for
$11 \le n \le 18$. For $n \ge 19$ only Dijkstra's classical
$M_n \le 3^n$ is available. Repro:

```
cd lean && lake build LeanMn.UpperBound.Theorem       # 32*3^(n-4) at n = 5..8; 4*3^(n-2) at n = 4..10
python3 probes/satlab/verify_new_witnesses.py         # 32*3^(n-4) at n = 9, 10
cd probes && python3 clb_generalize_n.py              # 4*3^(n-2), CLB construction, verify_system verdict per n (n = 5..15; clb_fast_generalize.py for larger n)
cd probes && python3 strip_cycle_stats.py 5 10        # cycle length 3n-2 and other statistics of the CLB and CUP-2 systems
```

---

**`conj:lb-allN`**: *Open question, with the tentative conjecture $M_n \ge 32 \cdot 3^{n-4}$ for $n \ge 5$.*

| $n$ | Status | Command |
|---|---|---|
| $5$ | established by complete SAT | `python3 probes/satlab/verify_small_n_lower_bounds.py` |
| $6$ | conjecture. Of the 22 classes with product below 288, 17 have a completed negative computation of mixed rigor and 5 have none: $(2,2,2,2,2,6)$, $(2,2,2,2,2,7)$, $(2,2,2,2,3,5)$, $(2,2,2,2,2,8)$, $(2,2,2,2,4,4)$ | none that decides the bound |
| $7$ | conjecture. No complete search was run | none |
| $8$ | conjecture. No lower-bound search below 2592 was run | none |
| $\ge 9$ | open, with no supporting evidence. $M_9$ could be smaller than 7776 | none |

For every $n \ge 6$ the only proved lower bound is the classical
$M_n > 2^n$ of the 1985 Stanford seminar. The v1.0 form of this conjecture
($M_n \ge 4 \cdot 3^{n-2}$ for $n \ge 9$) is false at $n = 9$ and
$n = 10$ by `thm:non-extension`. The Axis C sweeps at $n = 10, 11$ are
facts about the tested probes and are not evidence for a lower bound; see
`conj:axis-c`.

---

**`cor:asymptotic`**: *If `conj:ub-allN` and `conj:lb-allN` both hold then $M_n = 32 \cdot 3^{n-4}$ for $n \ge 5$, and hence $M_n^{1/n} \to 3$.*

No separate repro (conditional consequence of the two conjectures above).

---

### Section 6: detector and corpus

In this section "sub-threshold" refers to the reference threshold $B_n$
of the paper: $32 \cdot 3^{n-4}$ for $5 \le n \le 8$ and
$4 \cdot 3^{n-2}$ for $n \ge 9$. $B_n$ stratifies the corpus. It equals
$M_n$ at $n = 5$, it is an upper bound on $M_n$ for $n = 6, 7, 8$, and it
is larger than $M_n$ at $n = 9, 10$. The verdicts below are facts about the
stored records. At $n \ge 9$ a sub-threshold record is a candidate cycle on
a state vector with product below the ternary-strip product, and nothing
follows about whether its multiset admits a valid system.

**`obs:locus`**: *The LP detector's feasibility locus matches the
sub-threshold / at-threshold boundary on the stored corpus.*

Backing data: `corpus.json` (41028fd8ba34839337b78793f241a21afe0d291ee812d8c23cf6576968828c89),
`corpus_canonical.json` (paper-cited prefix `f4b017b1f57687cc`; the
canonical superset per the corpus reconciliation memo).

```
cd docs/topo_revival && python3 farkas_verify.py farkas_certificates.json
cd docs/topo_revival && python3 exact_check.py --self-test
```

The Farkas verifier re-checks infeasibility certificates for the 14
at-threshold witnesses without an LP solver; `exact_check.py` is the
exact rational post-check for the complementary (feasible, sub-threshold)
side.

---

**`obs:currency-null`**: *The Wave-2 circulation LP null-separates
the paper's verified witnesses from sub-threshold candidate records.*

```
cd docs/topo_revival && python3 longest_ter_run_restricted_check.py
```

The Wave-1..6 raw verdicts live under `docs/lean_docs/topo_revival/wave{2..6}/phase*_results.json`.
The $n = 9$ rows compare the valid ternary-strip cycle at product 8748
with nine candidate cycles at product 7776: five on orderings of
$\{2^3, 3^5, 4\}$ and four on orderings of $\{2^4, 3^4, 6\}$. Axis C
certifies that those nine cycles have no valid completion. The multiset
$\{2^3, 3^5, 4\}$ admits a valid system on another ordering,
$(2,2,3,4,3,3,3,3,2)$. Hence the rows do not contrast valid multisets
with invalid ones.

---

**`conj:tsided`**: *T+sided directed cycle on the verified corpus, restricted in v1.1 to $n \in \{5, \ldots, 8\}$.*

Conjecture. Empirical support:
`docs/lean_docs/topo_revival/wave6/phaseW6_t2_results.json`
(Wave-6 T2 upgrade of the P1.5 probe). The v1.0 form covered every good
cycle at $n \ge 9$ with product below $4 \cdot 3^{n-2}$. The good cycles
of the two new systems refute that form.

---

**`conj:axis-c`**: *Axis C fires on every sub-threshold candidate record, restricted in v1.1 to $n \in \{5, \ldots, 8\}$.*

The v1.0 form covered every record at $n \ge 9$ with product below
$4 \cdot 3^{n-2}$. It is refuted: the $n = 9$ and $n = 10$ systems have
products 7776 and 23328, and the sink kernel is empty on their good
cycles (`python3 probes/satlab/verify_new_witnesses.py` checks this).

The v1.0 sweeps stand as facts about the tested probes: Axis C fired on
320/320 probes at $n = 10$ and on 585/585 at $n = 11$ (one UNKNOWN SMT
verdict). They give no information about a multiset. The $n = 10$ sweep
covered all 291 multisets with product below 26244, including
$\{2^3, 3^6, 4\}$, which admits a valid system.

```
cd docs/axisc && python3 probe_axisc_n10_sweep.py
cd docs/axisc && python3 probe_cycle_smt.py
```

Sweep outputs are archived as
`docs/axisc/axc_n10_sweep_results.json`,
`docs/axisc/axc_n10_smt_sweep_results.json`,
`docs/axisc/axc_n11_sweep_results.json`,
`docs/axisc/axc_n11_smt_sweep_results.json`. The summary
`docs/axisc/axisc_n10_n11_findings.md` is a v1.0 memo; it is preserved
unedited and reads the sweeps as support for the retracted lower bound.

---

### Appendices

**`prop:hoffman`**: *Hoffman circulation duality (standard).*

Paper-internal statement of a textbook result; no separate repro.

---

**`lem:quasi-uni`**: *Quasi-unidirectionality (non-proof-critical optimization).*

Explicitly flagged non-proof-critical in Appendix C (`app:exhaust-sound`):
the final verifier rejects every candidate with 4+ cyclically
consecutive binary processors independently; the stored rejection
certificates therefore do not depend on this lemma. No separate repro.

---

**`lem:state-label-bijection`**: *State-label renaming is validity-preserving.*

Paper has the proof sketch; the clause-by-clause proof is
`docs/state_label_renaming_proof.md` (six properties checked, full
template-follow of `enumi:orbit-red`).

---

### ARG 1985 LCM bound (`sec:lower-arg`)

The script evaluates ARG's LCM functional on the non-adjacent orderings of
$\{2^3, 4, 3^{n-4}\}$ at $n = 8$ and $n = 9$, under each reading of "LCM
of block state counts". The values at the two sizes are equal or nested.
This is a statement about ARG's functional. v1.0 used it to argue that
ARG's bound does not explain a crossover at $n = 9$; there is no crossover
to explain.

```
cd docs/arg_lcm && python3 arg_lcm_finite_checks.py
```

`docs/arg_lcm/paper.md` is the v1.0 writeup. It is preserved unedited and
states the retracted claims.

---

### Lean-encoding audit (Appendix A)

Python ↔ Lean `IsValid` parity runner:

```
cd docs/parity && python3 parity_runner.py
```

Emits `parity_report.json` next to the runner. All stored small-$n$
witnesses must show `pass=True` on both the Python and Lean sides. The
`note` fields of the report (for example `M_6=288 sharp`) are v1.0 labels;
for $n = 6, 7, 8$ the products are upper bounds.

---

## Troubleshooting reproduction failures

* **`lake build` emits more than the expected 5 sorrys.** Confirm you
  are on the release tag: `git describe --tags` should match the paper's
  release. The 5 expected sorrys are all in the `LeanMn.Research` umbrella
  and are listed in `README.md` under "The research tree".

* **`driver.py` runs for a long time or rewrites `artifacts/rejections/`.**
  It was started without a flag, which launches the full search. Stop it,
  restore the directory with `git checkout -- artifacts/rejections`, and
  use `--summary-only` or `--replay PATH`.

* **`verify_small_n_lower_bounds.py` exits with status 2.** `kissat` is
  not on `PATH`. Install kissat 4.x and run the script again.

* **`exact_check.py --self-test` fails.** Confirm `python3 --version` is
  3.11 or newer and `pip install -r requirements.txt` succeeded (numpy,
  scipy, z3-solver pins are load-bearing).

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
