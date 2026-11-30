---
title: "Witness Primer: State-Product Records for Self-Stabilizing Token Rings"
author: "K Alexander A-M"
date: "April 2026"
geometry: margin=1in
fontsize: 11pt
---

> **Correction 2026-11-29 (v1.1).** This primer was written for v1.0.
> Two of its claims are retracted; see [`../CORRECTION.md`](../CORRECTION.md).
> (1) `M_9 = 8748` and the lower bound `M_n ≥ 4 · 3^(n-2)` for `n ≥ 9` are
> false. Valid systems exist at `n = 9` with product 7776 and at `n = 10`
> with product 23328, and there is no phase transition at `n = 9`.
> (2) The values at `n = 6, 7, 8` are upper bounds only. The exhaustive
> search that v1.0 cited for their lower bounds was never run. The exact
> values are `M_3 = 8`, `M_4 = 24` and `M_5 = 96`.
> (v1.2, 2026-11-30: `M_6 = 288` is now proved with computation; the values
> at `n = 7, 8` remain upper bounds only.)
> Sections 3.1, 3.5, 4, 5, 6, 7.1 and 8 were corrected on that date. The
> other sections are unchanged.

# Purpose

This primer is the second of a two-document onboarding for Knuth's 1985
open problem (minimize the state product of a self-stabilizing token ring).
It is a companion to [p2.md](p2.md), which gives the problem statement, the
three Dijkstra solutions, Knuth's optimization question, and the history
through 2024. The present document covers the other half of what a
lower-bound prover needs before attacking the problem: **what the
record-holding constructions look like**.

A reader who finishes p2.md and this document has everything needed to
start a lower-bound proof from scratch. We make no reference to any
in-progress attack; this is a snapshot of the state-product frontier as
set by known valid systems.

Recall the notation from p2.md §1: `n` processors `P_0, …, P_{n-1}` in a
ring; processor `P_i` has `m_i` states; transition function
`p_i' = f_i(p_{i-1}, p_i, p_{i+1})`; a valid ("self-stabilizing") system
satisfies liveness, mutual exclusion, closure, convergence, and fairness.
Write `M_n` for the minimum of `m_0 · m_1 · … · m_{n-1}` over all valid
systems on `n` processors. Every valid system on `n` processors
establishes `M_n ≤ ∏ m_i`; we call such a system a **witness**.

---

# 1. What a witness is

A witness is a concrete, verified valid system:

1. A state vector `ms = (m_0, …, m_{n-1})` with each `m_i ≥ 2`.
2. A transition table `f_i : Fin(m_{i-1}) × Fin(m_i) × Fin(m_{i+1}) → Fin(m_i)`
   for each processor.
3. A verification that the system satisfies Dijkstra's five properties
   (liveness, mutual exclusion, closure, convergence, fairness).

The witness certifies `M_n ≤ ∏ m_i`. A lower bound must rule out *every*
smaller product, that is, every `ms` with `∏ m_i` below the target, under every
possible choice of transition tables.

To verify a candidate system by computer you enumerate the configuration
space (size `∏ m_i`) and check each property. The largest enumeration
rerun for v1.2 is at `n = 16` (19,131,876 configurations, §5.4). The Python
verifier used throughout this project is
`probes/verifier.py` (function `verify_system(ms, fs)`);
accompanying scripts `verify_witnesses.py`, `clb_verify_8748.py`, and
`clb_witness_8748.py` check the witnesses described here. In addition,
the `n ∈ {4, …, 10}` portion of the frontier is mechanized in Lean
4 / Mathlib under `lean/LeanMn/`; the specific theorems
are named as they come up in §§3, 5, 7, 8.

A valid system partitions configurations into **good** and **bad**. In a
good configuration exactly one processor is privileged, and the good set
forms a single cycle (the **good cycle**) under the central daemon. The
five properties together say: every bad configuration converges to the
good cycle in finitely many steps, and every processor moves within one
lap around the cycle. The good cycle is the combinatorial heart of a
witness; its length, mover pattern, and shape determine most of the
construction's flavour.

---

# 2. Baseline witnesses (Dijkstra, 1974)

Three constructions from Dijkstra's original note (p2.md §2), all valid
for every `n ≥ 2`. None is tight for large `n`.

| Witness | `m_i` pattern | `M_n` ≤ … |
|---|---|---|
| Solution 1 (K-state uniform) | all `K ≥ n+1` | `(n+1)^n` |
| Solution 2 (4-state non-uniform) | 2, 4, 4, …, 4, 2 | `4^{n-1}` (line, not ring) |
| Solution 3 (3-state uniform) | all 3 | `3^n` |

Solution 3 is the classical uniform record: `M_n ≤ 3^n` for all `n`. The
lower bound `M_n > 2^n` (for `n > 4`) from the 1985 Stanford seminar
(p2.md §4.2) pins `M_n` into the gap `2^n < M_n ≤ 3^n`. The witnesses
below cut into the gap from above.

---

# 3. Small-n regime: `n ∈ {5, 6, 7, 8}`

## 3.1 Product formula

For `n ∈ {5, 6, 7, 8}` the best known upper bound is

    M_n ≤ 32 · 3^(n-4).

It is realized by the "3-binary + 1-quaternary + ternary fill" family
below. At `n = 5` the bound is exact: `M_5 = 96`, and the lower bound
comes from a complete SAT search
(`probes/satlab/verify_small_n_lower_bounds.py`). At `n = 6` the matching
lower bound is proved with computation in v1.2 (`M_6 = 288`); at `n = 7, 8` no
matching lower bound is proved. v1.0 stated all four values as exact.

| `n` | product | factorization | status |
|---|---|---|---|
| 5 | 96   | `2^3 · 3  · 4` | exact |
| 6 | 288  | `2^3 · 3^2 · 4` | upper bound |
| 7 | 864  | `2^3 · 3^3 · 4` | upper bound |
| 8 | 2592 | `2^3 · 3^4 · 4` | upper bound |

Small cases outside this primer's scope: `M_3 = 8` (Gray code, p2.md
§4.1). At `n = 4` the value depends on the model. The 1985 notes drop
the requirement that the good configurations form one cycle, and in
that model the product 16 on `(2, 2, 2, 2)` is attained by a system
with two good cycles of 8 configurations
(`probes/audit_v1.2/upper/gray_two_cycles_n4.py`). In the model of this
primer (one good cycle), `M_4 = 24` with witness `ms = (2, 2, 2, 3)`;
the Lean statement is `M_4_eq_24` (`LeanMn/SmallN/Theorem.lean`), for
the predicate `valid` described in `lean/KNOWN_ISSUES.md`. A looser
`(2, 2, 2, 4)` witness at product 32 also exists (stored as
`witness_n4` in `verify_witnesses.py`, and as `w4System` in
`LeanMn/SmallN/Defs.lean`).

## 3.2 Shape of the witnesses

Every witness in this regime uses the same ingredient list:

- **Three consecutive binary processors** (`m = 2`).
- **One quaternary processor** (`m = 4`), separated from the binary
  block by at least one ternary buffer.
- **Ternary fill** (`m = 3`) at the remaining positions.

The state product is therefore `2^3 · 4 · 3^{n-4} = 32 · 3^{n-4}`,
independent of where the quaternary and ternary positions sit in the
ring (subject to the buffer requirement).

A concrete set of placements used by the verified witnesses in
`docs/verify_witnesses.py`:

| `n` | `ms` | witness label |
|---|---|---|
| 5 | `(2, 2, 2, 3, 4)`          | `witness_n5` |
| 6 | `(2, 2, 2, 4, 3, 3)`       | `witness_n6` |
| 7 | `(3, 2, 2, 2, 3, 4, 3)`    | `witness_n7` |
| 8 | `(2, 2, 3, 4, 3, 3, 2, 3)` | `witness_n8` |

These are not the only valid placements: the multiset `{2^3, 4, 3^{n-4}}`
admits many cyclic orientations, and most of them carry a valid system
under a suitable rule table.

## 3.3 The good cycle is "other"-type

The good cycles of the small-n witnesses are neither a pure **sweep**
(mover walking uniformly around the ring once per lap) nor a pure
**bounce** (mover going up then down). They are mixed:
bounce-with-detours, with the quaternary processor serving as a local
pivot and the ternary processors threading through the binary block.

Empirically measured good-cycle lengths `L` for the witnesses above:

| `n` | `L` |
|---|---|
| 5 | 18 |
| 6 | 35 |
| 7 | 52 |
| 8 | 55 |

No closed-form description of `L(n)` is known in this regime. The
cycle length and mover pattern change qualitatively from one `n` to the
next, and there is no single parameterized family that generates all four.
Each witness is, in effect, a hand-solved combinatorial puzzle
consistent with the shared skeleton above.

## 3.4 A worked example: `n = 5`, product 96

State vector `ms = (2, 2, 2, 3, 4)`. Verified good cycle has length 18
and visits every processor at least once (fairness).

The transition tables are given in full in `witnesses.md` (this
directory) under "n = 5". P0, P1, P2 are binary; P3 is ternary; P4 is
quaternary. The binary block `P0 P1 P2` sits at positions 0–2; the
quaternary `P4` is at position 4, separated from the binary block by
the ternary buffer `P3`.

The witness was found by a combination of search over placements and
hand-tuning of the rule tables; it is not unique. Any reader who wants
to reproduce a witness from scratch can run `verify_witnesses.py` for
the stored tables, or enumerate rule tables for a chosen `ms` by
brute-force verifying each property.

## 3.5 Why `32 · 3^{n-4}` at small `n`?

Informal intuition (not a proof): the quaternary processor supplies
enough local freedom to absorb the conflicts that three consecutive
binary processors would otherwise create. Three binaries together force
a wave to propagate across them unidirectionally (the 1985 seminar's
"quasi-unidirectionality" argument, p2.md §4.2); the quaternary at
distance 2 from the block is exactly the state budget needed to let
the wave re-enter the block after traversing the ternary ring. The
fourth state of the quaternary is not "wasted": removing it (dropping
to ternary) breaks the good cycle at every tested placement.

v1.0 added here that the pattern fails at `n = 9`. That is false: the
same pattern gives valid systems at `n = 9` and `n = 10` (see §4).

## 3.6 Lean formalization

The four small-n witnesses are formalized in `LeanMn/SmallN/Defs.lean`
as `w5System`, `w6System`, `w7System`, `w8System` at the placements
above. The packaged theorem is

```lean
theorem upper_bound_small (n : Nat) (h5 : 5 ≤ n) (h8 : n ≤ 8) :
    ∃ sys : System, valid sys ∧ stateProduct sys.rs = 32 * 3 ^ (n - 4)
```

in `LeanMn/UpperBound/Theorem.lean`. The statement does not mention the
number of processors of `sys`, and the predicate `valid` has no liveness
clause, so the statement is weaker than `M_n ≤ 32 · 3^{n-4}`
(`lean/KNOWN_ISSUES.md`). The systems of the proof have `n` processors.
The statements with the ring size and all six properties are in the
separate project `lean-counterexample/`. Validity is proved per-n by an
explicit good cycle plus a bad-configuration rank function that strictly
decreases on every bad step; the rank tables are checked by
`native_decide +revert`. The theorem depends on the axioms `propext`,
`Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and
`Lean.trustCompiler`. The last two come from `native_decide`, which
trusts the Lean compiler for the evaluation
(`probes/audit_v1.2/upper/leanmn_statements.out`).

---

# 4. `n = 9` and `n = 10`: the same product is realized

v1.0 of this primer claimed in this section that no valid system exists
on the multiset `{2^3, 4, 3^5}` at `n = 9`, that `M_9 = 8748`, and that
the ratio `M_n / M_{n-1}` jumps to `27/8` at `n = 9` (a "phase
transition"). The three claims are false.

## 4.1 The two systems

| `n` | `ms` | product | good-cycle length | firings per processor |
|---|---|---|---|---|
| 9  | `(2, 2, 3, 4, 3, 3, 3, 3, 2)`    | `32 · 3^5 = 7776`  | 64 | `[2, 6, 14, 16, 6, 6, 7, 5, 2]` |
| 10 | `(2, 2, 3, 4, 3, 3, 3, 3, 3, 2)` | `32 · 3^6 = 23328` | 71 | `[2, 6, 14, 16, 6, 6, 9, 7, 3, 2]` |

Both systems use the ingredient list of §3.2: three cyclically
consecutive binary processors, one quaternary processor separated from
the binary block by a ternary buffer, and ternary fill elsewhere. Hence

    M_9 ≤ 7776   and   M_10 ≤ 23328.

The rule tables are in `witnesses/witness_n9_p7776.json` and
`witnesses/witness_n10_p23328.json`. `verify_witnesses.py` accepts both
systems, a second verifier accepts them, and the Lean kernel checks
their validity in `lean-counterexample/` (see §7).

## 4.2 Why v1.0 was wrong

The `n = 9` claim rested on a search with a time limit of 600 s per
orientation (`probes/n9_sweep.py`). An orientation on which the search
found nothing within the limit was recorded as failing. A timeout is not
a proof that no system exists.

## 4.3 Ratios

The only known ratio of consecutive exact values is `M_5 / M_4 = 4`.
The upper bounds `32 · 3^{n-4}` for `n ∈ {5, …, 10}` have ratio 3.
Whether `M_n / M_{n-1} = 3` for any `n ≥ 6` is open.

## 4.4 ARG's LCM constraint

The systems of §3 and §4.1 rely on three consecutive binary processors.
The 1985 seminar's quasi-unidirectionality bound says four or more
consecutive 2-state processors is outright impossible (p2.md §4.2,
RFC's observation).

ARG's 1985 LCM constraint (p2.md §4.3) lower-bounds the LCM of
non-binary block state counts when non-adjacent 2-state processors are
present. It says nothing about this family:

1. Every known valid witness at `n ∈ {4..10}` has *adjacent* binaries.
   ARG's hypothesis requires non-adjacency, so the bound is silent on
   every valid construction in the family.
2. On the *non-adjacent* orientations of `{2^3, 3^{n-4}, 4}` that ARG
   does cover, the LCM-functional values are identical or nested
   between `n = 8` and `n = 9`; see
   [`docs/arg_lcm/paper.md`](arg_lcm/paper.md), a v1.0 memo that is
   preserved unedited.

---

# 5. The ternary-strip witness (product `4 · 3^(n-2)`)

## 5.1 The ternary-strip state vector

For every tested `n` (Lean for `n ∈ {4, …, 10}`, Python for
`n ∈ {5, …, 16}`; §5.4), a valid system exists at

    ms = (2, 3, 3, …, 3, 2)

with product `2 · 3^{n-2} · 2 = 4 · 3^{n-2}`. We call this the
**ternary-strip** state vector. Two distinct rule tables on this
state vector are relevant:

- **CLB** ("canonical large-n"): more compact good cycle
  (`n² − 2n + 8` good configurations); Python-verified for
  `n ∈ {5, …, 16}`. Described in §5.2–§5.4.
- **CUP-2**: same state vector, different rule table (87 entries,
  n-independent); good cycle has `(n+2)(n+3)/2 − 5` configurations;
  Lean-formalized for `n ∈ {4, …, 10}` via per-n rank certificates.
  See §5.6.

Both rule tables give the same state product `4 · 3^{n-2}`, so both
yield the same upper bound `M_n ≤ 4 · 3^{n-2}`.

The shape is minimal: binary processors at the two endpoints `P_0` and
`P_{n-1}`, ternary fill everywhere in between. There is no quaternary,
no consecutive binary, no buffer structure. The construction is
uniform in `n`: one recipe covers every ring size.

## 5.2 The good cycle is a bounce

The good cycle is an **up-down bounce**: a wave travels from `P_0` up
to `P_{n-1}` and back down to `P_1`. In mover-sequence notation the
privileged processor at successive steps is

    0, 1, 2, …, n-1, n-2, n-3, …, 1, 0, 1, 2, …   (repeating)

with length `3n - 2`. One full lap fires each of the binary endpoints
twice and each of the `n - 2` ternary interior positions three times, closing
after `3n - 2` steps. More concretely, after three complete laps the
composed permutation on states returns every processor to its initial
value, so the bounce closes at period `3n - 2`, not `n - 1` or `2n - 2`.

Cycle statistics:

| quantity | value |
|---|---|
| good-cycle length | `3n - 2` |
| configurations with exactly one privilege along every execution (the good cycle plus `n² - 5n + 10` bad configurations; v1.0 called this count "good configurations") | `n² - 2n + 8` |
| worst-case convergence steps | `⌊(3n² - 4n - 11) / 4⌋ = Θ(n²)` |
| free entries to fix for liveness | `n - 3` |

The `n - 3` figure counts bad configurations that, after good-targeting
completion of the free transition-table entries, still have no
privileged processor; one additional transition-table entry per dead
configuration is enough to restore liveness. The completion procedure
is deterministic given the good cycle and minimizes the number of
non-good → non-good edges (a reasonable convergence heuristic).

## 5.3 The `n = 9` witness

For `n = 9`, the construction gives

    ms  = (2, 3, 3, 3, 3, 3, 3, 3, 2)
    product = 4 · 3^7 = 8748
    good cycle length = 25
    good configurations = 71
    bad configurations = 8677
    liveness fixes = 6

This system gives `M_9 ≤ 8748`. It is not the best known bound at
`n = 9`: §4 gives 7776. The CLB transition tables are
produced by `probes/clb_witness_8748.py`; verification
is by `probes/clb_verify_8748.py` (and
`verifier.py:verify_system`).

The Lean upper-bound proof at `n = 9` takes the CUP-2 rule table
(§5.6) on the same state vector, not CLB. Both give
`M_9 ≤ 8748`; CLB has the more compact good cycle but its convergence
argument stays unformalized, while CUP-2 has an explicit per-n rank
certificate suitable for Lean.

## 5.4 Verification at larger `n`

The CLB construction was verified in Python for `n ∈ {5, …, 16}` in
the reruns for v1.2: `n = 5, …, 14` with `verify_system`
(`probes/audit_v1.2/upper/clb_rerun_5_14.out`) and `n = 15, 16` with the
checks inside `probes/clb_fast_generalize.py`
(`probes/audit_v1.2/upper/clb_fast_generalize_15_16.out`), up to
19,131,876 configurations at `n = 16`. In every rerun the system is
valid, which gives, by computation,

    M_n ≤ 4 · 3^{n-2} for all n ∈ {5, …, 16}.

For `n = 17` and `n = 18` the only record is the table of
`exploration_logs/exploration_log_clb.md` (runs of 499 s and 1470 s,
both reported valid). These two runs were not repeated for v1.2.

The Lean formalization uses the sibling CUP-2 rule table (§5.6) on the
same state vector and certifies the same bound for `n ∈ {4, …, 10}`.
For `n ≥ 11`, no Lean upper-bound theorem is provided; the paper
cites Dijkstra's 1974 classical `M_n ≤ 3^n` construction (p2.md §2,
"Solution 3") as the fallback universal bound.

At `n ∈ {5, …, 10}` the `4·3^{n-2}` bound is not the best known:
`32 · 3^{n-4}` is realized (§3, §4). For `11 ≤ n ≤ 16` it is the best
explicit upper bound verified by a rerun. It is not conjectured to be sharp for any `n`.

## 5.5 Historical looser construction (Sol 3 v1)

One further related construction is worth naming briefly: **Sol 3 v1**,
with `ms = (2, 3, 3, …, 3)`, with one binary at an endpoint, ternary
elsewhere. Product `2 · 3^{n-1}`. Valid for `n ≥ 3`; gives
`M_n ≤ 2 · 3^{n-1}`, looser than `4 · 3^{n-2}` by a factor `3/2`.
Historical interest only: it is the simplest valid non-uniform family
beyond Dijkstra's originals, showing that the distinguished-processor
trick extends beyond the uniform 3-state case.

## 5.6 CUP-2: the Lean-formalized large-n witness

The ternary-strip state vector `(2, 3, …, 3, 2)` carries a second
valid rule table, **CUP-2**, distinct from the CLB rule table of
§5.2–§5.4. CUP-2 properties:

| quantity | value |
|---|---|
| state vector | `(2, 3, …, 3, 2)` |
| state product | `4 · 3^{n-2}` |
| good-cycle length | `3n − 2` |
| good configurations | `(n+2)(n+3)/2 − 5` |
| rule-table size | 87 entries (n-independent) |
| rule-table split | 45 privileged / 40 copy-neighbor / 5 anomalous |

CUP-2 allocates more of the state-product budget to the good cycle than
CLB does (compare `(n+2)(n+3)/2 − 5` with CLB's `n² − 2n + 8`); in
exchange, its convergence argument is structurally cleaner. On paper the
convergence is fully analytic (`O(n²)` via a two-level potential
function). The Lean formalization uses an equivalent but more
machine-tractable device: a per-n rank function on bad configurations,
strictly decreasing on every bad step, sealed by `native_decide +revert`
on a pre-computed rank table.

The packaged theorem is

```lean
theorem upper_bound_cert (n : Nat) (h4 : 4 ≤ n) (h10 : n ≤ 10) :
    ∃ sys : System, valid sys ∧ stateProduct sys.rs = 4 * 3 ^ (n - 2)
```

in `LeanMn/UpperBound/Theorem.lean` (sorry-free). The 87-entry rule
table is in `LeanMn/Tables.lean`; the good cycle is in
`LeanMn/Cycle.lean`; the per-n rank certificates (`cup2Converges4`
through `cup2Converges10`) live in `LeanMn/SmallN/Cup2Convergence.lean`
and are auto-generated by
`probes/gen_cup2_ranks.py`. The axioms are those of
`upper_bound_small` (§4), and the two limits of that statement (no ring
size, no liveness clause) apply. For `n ≥ 11` there is no Lean upper-bound theorem; the paper
cites Dijkstra's 1974 classical `M_n ≤ 3^n` construction.

---

# 6. What a lower-bound prover must do

Combining p2.md §3 with the witness data above, a proof of
`M_n ≥ (stated product)` must refute the existence of a valid system
at every smaller product. The witnesses tell you exactly what structure
such a proof cannot accidentally rule out:

## 6.1 Targets the LB must match

- **Open target, `n ≥ 6`**: show that every `ms` with
  `∏ m_i < 32 · 3^{n-4}` admits no valid system. This is proved at
  `n = 5` only. For larger `n` it is a tentative conjecture, and `M_9`
  could be smaller than 7776.
- **The v1.0 target at `n ≥ 9`**, `M_n ≥ 4 · 3^{n-2}`, is false.

A lower bound of the form `M_n ≥ c · 3^n` for all `n` would settle
Knuth's asymptotic question: combined with `M_n ≤ 3^n`, it would give
`lim M_n^{1/n} = 3`, resolving both the `limsup < 3` and `liminf > 2`
questions from p2.md §3.

## 6.2 Structural features the LB must respect

- Three consecutive binary processors are **compatible** with a valid
  system at `n = 5, 6, 7, 9, 10` (the systems of §3 and §4; at `n = 8`
  the binary processors of the stored system are at positions 0, 1, 6).
  Any argument that blocks three
  consecutive binaries proves too much.
- A single quaternary processor separated from a binary block is the
  "extra state budget" that carries this family. An LB that ignores
  quaternary placements cannot reach `32 · 3^{n-4}`.
- Binary endpoints with a ternary strip between them form a valid
  system at every tested `n`. Any LB must allow this shape to survive.
- The 1985 seminar's quasi-unidirectionality result (p2.md §4.2) is
  the principal non-computational structural fact currently available
  at the ring level. ARG's 1985 LCM constraint (p2.md §4.3) also
  applies in its stated regime, but is silent on every known valid
  witness (all have adjacent binaries, outside ARG's hypothesis) and
  takes equal or nested values at `n = 8` and `n = 9` on the
  orientations it does cover; see `docs/arg_lcm/paper.md`. The witnesses above are
  consistent with quasi-unidirectionality and outside ARG's scope.

## 6.3 What shape the LB obligation takes

A lower bound at threshold `T` must rule out every finite candidate
`(ms, f_0, …, f_{n-1})` with `∏ m_i < T`. Two common attack shapes:

1. **Good-cycle obstruction.** Show that no cyclic sequence of
   configurations can satisfy mutual exclusion + closure + fairness at
   any `ms` with `∏ m_i < T`. A good cycle, if it exists, has a rich
   combinatorial structure (mover pattern, privileged-at-each-step
   invariant, closure of the transition table on the cycle), and the LB
   argues that this structure is inconsistent at sub-threshold
   products.
2. **Bad-configuration obstruction.** Show that at sub-threshold `ms`,
   some bad configuration is necessarily fixed by the transition table
   (has no privileged processor) or participates in a bad cycle. This
   rules out liveness or convergence directly.

Historical LB progress on this problem has attacked shape (1). The 1985
seminar's `M_n > 2^n` for `n > 4` uses a bad-cycle construction, a
member of shape (2). Both shapes are open research territory at the
`32 · 3^{n-4}` threshold.

## 6.4 Useful handholds (not proofs)

- **ARG's binary-count conjecture** (p2.md §4.4): conjecturally no
  valid system has more than a constant number of binary processors
  for large `n`. The ternary-strip witness has two binaries, and the
  systems of §3 and §4 have three. v1.0 derived the constant `2` from
  the bound `M_n ≥ 4 · 3^{n-2}`, which is false.
- **The wave-filter perspective** (p2.md §4.5): Knuth's informal
  intuition is that a valid system filters `k`-waves down to
  `⌈k/2⌉`-waves per lap; the ceiling direction is the hard one. The
  ternary-strip witness is a minimal such filter (the bounce pattern
  is the shortest non-trivial wave on a ring with binary endpoints).

---

# 7. Reproducing the data

All witnesses described here are checked by scripts and Lean theorems
in the project tree. A clean-room reproduction does not need to trust
any prior work.

## 7.1 Python verification (all ranges)

- `probes/verifier.py`: generic verifier. `verify_system(ms, fs)`
  checks all five Dijkstra properties from a state vector and a list of
  transition functions.
- `docs/verify_witnesses.py`: small-n witnesses (n=4..8).
  Prints one `PASS` line for each stored witness.
- `probes/clb_witness_8748.py`: builds the `n = 9`
  ternary-strip CLB witness from the bounce cycle plus good-targeting
  completion plus liveness fixes.
- `probes/clb_verify_8748.py`: dedicated verification
  pass on the `n = 9` CLB witness (71 good configs, 8677 bad configs,
  fairness by firing-sequence check).
- `probes/audit_v1.2/upper/clb_rerun.py`: builds the ternary-strip CLB
  system for a range of `n` and checks it with `verify_system`
  (recorded for `n = 5, …, 14`).
- `probes/clb_fast_generalize.py`: the same construction with its own
  checks, on numpy arrays (recorded for `n = 15, 16`; needs numpy).
- `probes/gen_cup2_ranks.py`: generates the per-n
  CUP-2 rank certificates consumed by Lean.

```
cd <repo-root>
python3 docs/verify_witnesses.py           # n = 4..8 (small-n + w4opt)
python3 probes/satlab/verify_new_witnesses.py   # n = 9, 10 (product 32·3^(n-4))
python3 probes/clb_verify_8748.py          # n = 9 (CLB, product 8748)
python3 probes/audit_v1.2/upper/clb_rerun.py 5 14   # n = 5..14 (CLB)
python3 probes/clb_fast_generalize.py 15 16         # n = 15, 16 (CLB, needs numpy)
```

The first two scripts print `PASS` for every system and exit with
status 0. The recorded outputs of the last three commands are in
`probes/audit_v1.2/upper/`.

## 7.2 Lean verification (n ≤ 10)

The Lean upper-bound theorems `upper_bound_small` (n = 5..8) and
`upper_bound_cert` (n = 4..10) both live in
`LeanMn/UpperBound/Theorem.lean`, re-exported as
`upper_bound_small'` / `upper_bound_cert'` from `LeanMn/Main.lean`.
Additionally, `LeanMn/SmallN/Theorem.lean` states `M_4_eq_24`
(both bounds for `n = 4`) and `LeanMn/ModelTest/DijkstraSol3.lean`
certifies Dijkstra's 1974 Solution 3 as valid in our model at
`n = 4, K = 3` (a model-correctness test, not a record witness).

```
cd lean
lake exe cache get         # one-time Mathlib fetch (~minutes, cached after)
lake build LeanMn.UpperBound    # UB-reachable build, zero sorry
lake build LeanMn.Main          # full re-exports
```

The UB-reachable files contain no `sorry`. Their theorems depend on
the axioms `propext`, `Classical.choice`, `Quot.sound`,
`Lean.ofReduceBool` and `Lean.trustCompiler`; the last two come from
`native_decide` on the finite rank tables. In `lean/`, the command
`lake build` without a target builds nothing; name the target as above
(`lean/KNOWN_ISSUES.md`).

---

# 8. Summary table

| `n` range | construction | `ms` shape | product | tight? | Lean-certified |
|---|---|---|---|---|---|
| `n = 3` | Gray code | `(2, 2, 2)` | 8 | yes, exact | upper bound: `upper_bound_3` in `lean-counterexample/` |
| `n = 4` (central-daemon) | endpoint-binary + ternary | `(2, 2, 2, 3)` | 24 | yes, exact | yes: `M_4_eq_24` (predicate without liveness) |
| `n = 4` (model without connectedness: several good cycles allowed) | two cycles of 8 configurations, one of them the Gray-code cycle of the 1985 notes | `(2, 2, 2, 2)` | 16 | yes in that model (no vector has a smaller product) | no (different model) |
| `n = 5` | 3 binary + 1 quaternary + ternary | `(2, 2, 2, 3, 4)` | 96 | yes, exact | yes: `upper_bound_small` (upper bound) |
| `n = 6` | 3 binary + 1 quaternary + ternary | `(2, 2, 2, 4, 3, 3)` | 288 | yes, exact (v1.2, proved with computation) | yes: `upper_bound_small` (upper bound) |
| `n = 7, 8` | 3 binary + 1 quaternary + ternary | `{2^3, 4, 3^{n-4}}` (various placements) | `32 · 3^{n-4}` | upper bound only | yes: `upper_bound_small` |
| `n = 9, 10` | 3 binary + 1 quaternary + ternary | `(2, 2, 3, 4, 3, 3, 3, 3, 2)`, `(2, 2, 3, 4, 3, 3, 3, 3, 3, 2)` | 7776, 23328 | upper bound only | yes: `lean-counterexample/` (kernel-checked) |
| `n ∈ {4, …, 10}` | endpoint-binary ternary strip (CUP-2) | `(2, 3, …, 3, 2)` | `4 · 3^{n-2}` | no (weaker than the rows above) | yes: `upper_bound_cert` |
| `n ∈ {11, …, 16}` | endpoint-binary ternary strip (CLB) | `(2, 3, …, 3, 2)` | `4 · 3^{n-2}` | best known, not known to be tight | no, Python-verified only |
| `n = 17, 18` | the same | `(2, 3, …, 3, 2)` | `4 · 3^{n-2}` | best known, not known to be tight | no; log record only, not rerun for v1.2 |
| `n ≥ 19` | Dijkstra 1974 (classical) | uniform 3-state | `3^n` | loose | no, paper citation only |

Lean theorems of `lean/LeanMn` (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`; predicate `valid` without liveness clause, see `lean/KNOWN_ISSUES.md`):

- `upper_bound_small`: a system with `valid` and product `32 · 3^{n-4}` exists, for `n ∈ {5..8}` (the statement does not fix the ring size)
- `upper_bound_cert`: the same with product `4 · 3^{n-2}`, for `n ∈ {4..10}`
- `M_4_eq_24`: a system on 4 processors with `valid` and product 24 exists, and none with a smaller product
- `TokenRing.N9.M9_le_7776` and `TokenRing.N10.M10_le_23328`: `M_9 ≤ 7776`
  and `M_10 ≤ 23328`, in the separate project `lean-counterexample/` (no
  Mathlib, `decide +kernel`, no `native_decide`)

Paper-level fallback at `n ≥ 11` is Dijkstra's 1974 classical `M_n ≤ 3^n`
(p2.md §2, "Solution 3"); no Lean theorem in that range.

For a cold reader: that table plus p2.md is the entire briefing. The
rest of a lower-bound proof is yours to invent.
