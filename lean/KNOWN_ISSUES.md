# Known issues of the Mathlib development `lean/LeanMn`

Date: 2026-11-30. The Lean sources of `LeanMn/` are frozen for the v1.2
release, because an edit of a source file would invalidate the stored build.
Some of their comments are wrong, and some statements are weaker than a reader
may expect. This file lists the points. Each point gives the file and the
lines, and it was checked by reading the source on the date above. No Lean
command was run for this file. Where a point rests on a Lean output, the
output is a stored file of `probes/audit_v1.2/upper/` and the point names it.

The separate project `lean-counterexample/` (no Mathlib) has none of the
limits 1 to 3: its predicate has all six properties, its statements fix the
number of sites, and its checks run in the Lean kernel.

## 1. The predicate `valid` has no liveness clause

`LeanMn/Dijkstra.lean`, lines 41 to 78.

- `GoodCycle` (line 41) has the fields `configs`, `nonempty`,
  `unique_privileged`, `closed`, `distinct` and `fair`.
- `converges sys gc` (line 74) is `WellFounded (badStep sys gc)`.
- `valid sys` (line 77) is `∃ gc : GoodCycle sys, converges sys gc`.

No clause says that every configuration has a privileged processor. A
configuration outside the good cycle with no privileged processor has no
successor, and well-foundedness of `badStep` allows it.
`probes/audit_v1.2/upper/valid_without_liveness.lean` states a theorem
`valid_without_liveness`: a system on 4 processors with product 24 satisfies
`valid` and has a configuration with no privileged processor. Its recorded
output is `valid_without_liveness.out` in the same directory.

Consequence: a theorem `∃ sys, valid sys ∧ ...` of this development is weaker
than the existence of a valid system in the sense of the paper. The Python
verifiers check liveness for the systems of the upper-bound theorems
(`docs/verify_witnesses.py`, `probes/strip_cycle_stats.py`).

## 2. Two theorems do not fix the ring size

`LeanMn/UpperBound/Theorem.lean`, lines 23 to 24 and 43 to 44.

```lean
theorem upper_bound_small (n : Nat) (h5 : 5 ≤ n) (h8 : n ≤ 8) :
    ∃ sys : System, valid sys ∧ stateProduct sys.rs = 32 * 3 ^ (n - 4)

theorem upper_bound_cert (n : Nat) (h4 : 4 ≤ n) (h10 : n ≤ 10) :
    ∃ sys : System, valid sys ∧ stateProduct sys.rs = 4 * 3 ^ (n - 2)
```

Neither statement mentions `sys.rs.n`. As stated, each says that some system
with some number of processors has the product. The theorems of
`LeanMn/SmallN/Theorem.lean` do fix the size (`M_4_upper`, line 24, has
`sys.rs.n = 4`; `M_4_lower`, line 29, has the hypothesis `sys.rs.n = 4`).
`probes/audit_v1.2/upper/leanmn_statements.out` records that the systems used
in the two proofs have `n` processors.

## 3. `native_decide` and its axioms

The word `native_decide` occurs on 301 lines of 27 files of `LeanMn/`
(`grep -rw native_decide LeanMn --include='*.lean'`; the count includes
comments). `native_decide` evaluates a decision procedure with compiled code
and trusts the Lean compiler for the result. A theorem that depends on it has
the axioms `Lean.ofReduceBool` and `Lean.trustCompiler`.

`probes/audit_v1.2/upper/leanmn_statements.out` (lines 64 to 76) records the
axioms of `M_4_upper`, `M_4_lower`, `M_4_eq_24`, `upper_bound_small` and
`upper_bound_cert`: `propext`, `Classical.choice`, `Lean.ofReduceBool`,
`Lean.trustCompiler` and `Quot.sound`. A sentence of the form "no axioms
beyond Lean's kernel" about these theorems is false. The same file (lines 84
to 116) records the numbers of declarations closed by `native_decide` on which
they depend: 4 for `M_4_lower`, 5 for `M_4_upper`, 20 for `upper_bound_small`
and 46 for `upper_bound_cert`.

## 4. `lake build` without a target builds nothing

`lakefile.lean`, line 9: the library is declared by `lean_lib LeanMn where`
with no `@[default_target]` attribute, and the file declares no other target.
`lake build` without a target therefore compiles no module of `LeanMn`. Use

```
cd lean
lake exe cache get
lake build LeanMn
```

`LeanMn.lean` imports `LeanMn.Main` only. The modules with `sorry` are built
by `lake build LeanMn.Research` (point 8). The header of
`LeanMn/Research.lean` (lines 10 to 14) speaks of "the default `lake build`
target"; there is none.

## 5. The header of `LowerBound/SmallN/LB2222.lean` describes a proof that `M_4_lower` does not use

`LeanMn/LowerBound/SmallN/LB2222.lean`, lines 1 to 15. The header says that
the file "discharges `M_4_lower`" by an exhaustive depth-first search over
fair directed cycles on Q4, with "~46s native_decide". The searches are
`allQ4CyclesBlocked` (line 99), `allQ4CyclesBlocked16` (line 105) and
`allQ4CyclesBlockedV2` (line 5136), each closed by `native_decide` (lines 103,
108 and 5140).

`M_4_lower` (`LeanMn/SmallN/Theorem.lean`, line 29) is
`M_4_lower_proved` (`LB2222.lean`, line 6475). According to
`probes/audit_v1.2/upper/leanmn_statements.out` (lines 84 to 88), `M_4_lower`
depends on four declarations closed by `native_decide`: `dec_enc`, `enc_dec`,
`encCfg_flipCfg` and
`hasExplicitBadCycle_of_wordFromChoiceFun4_len15_count4`. None of the three
searches is among them. The header describes an earlier proof, which is still
in the file.

## 6. The header of `SmallN/Theorem.lean` announces a general lower bound that is false

`LeanMn/SmallN/Theorem.lean`, lines 10 to 13: "The general M_n = 4·3^(n-2)
lower bound for n ≥ 5 will be provided by the new SK-based formalization
[...]. Once that lands, M_5..M_8 (and the parametric M_n for n ≥ 9) will be
added here as corollaries."

The bound `M_n ≥ 4·3^(n-2)` is false at n = 9 and n = 10: valid systems with
products 7776 and 23328 exist (`witnesses/witness_n9_p7776.json`,
`witnesses/witness_n10_p23328.json`; the Lean statements are in
`lean-counterexample/`). It is also false as written for n = 5 to 8, where
systems with product `32·3^(n-4)` exist. The file states the n = 4 theorems
only (`M_4_upper`, `M_4_lower`, `M_4_eq_24`, lines 24 to 38). See
`../CORRECTION.md`.

## 7. `LowerBound/SmallN/CloudsLB.lean` lists gap products for which no system is known

`LeanMn/LowerBound/SmallN/CloudsLB.lean`, lines 8 to 19. The header says that
valid systems exist in the gap `[32·3^(n-4), 4·3^(n-2))` and gives as
examples

- n = 6: (2,2,2,3,3,3) "family", product 216 (line 13);
- n = 7: (2,2,2,2,3,3,3), product 432 (line 14);
- n = 8: (2,2,2,3,3,3,3,3), product 1944 (line 15).

The repository holds no valid system on any of these three state vectors. The
three products are below `32·3^(n-4)` (288, 864 and 2592), so they are not in
the stated gap either. The example for n = 5, (2,2,2,3,4) with product 96
(line 12), is the stored system. The same header (lines 5 to 6) calls
`M_n = 32·3^(n-4)` for n = 5 to 8 the "sharp" bound; this is established for n = 5
and n = 6 only (M_5 = 96 and M_6 = 288, both proved with computation), and 864
and 2592 are upper bounds on M_7 and M_8. The module is imported by `LeanMn/Research.lean` only (line 35) and
depends on the modules with `sorry` of point 8.

## 8. `Research.lean` says 8 `sorry`; there are 5, in 3 modules

`LeanMn/Research.lean`, lines 17 to 18: "this tree contains 8 `sorry`
placeholders across the 4 SK modules below". The four modules are imported on
lines 29 to 32. The `sorry` terms in them are:

| Module | Lines |
|---|---|
| `LeanMn/LowerBound/SK/EdgeMajorityB2.lean` | 111, 124 |
| `LeanMn/LowerBound/SK/HammingTube.lean` | 177, 198 |
| `LeanMn/LowerBound/SK/SlabCountingRing.lean` | 492 |
| `LeanMn/LowerBound/SK/CloudsTheorem.lean` | none |

That is 5 `sorry` terms in 3 modules. The count is by
`grep -rnw sorry LeanMn --include='*.lean'`, with the occurrences in comments
removed by reading.

The same search finds 11 more `sorry` terms in files that
`LeanMn/Research.lean` and `LeanMn/Main.lean` do not import directly:
`LeanMn/LowerBound/SK/Attic/BinaryCubeProj.lean` (lines 27, 33, 41),
`PhaseChange.lean` (22), `Skeleton.lean` (80), `Witness.lean` (49, 72) and
`TailTheorem.lean` (69, 85, 101) in the same directory, and
`LeanMn/Convergence/attic/post_sk_2026-04-20/ConstLayerDAG.lean` (10054).
The import graph of these files was not traced.

The modules imported by `LeanMn/Main.lean` (lines 1 to 7) are the ones behind
the theorems of the paper. This file does not report a build of them; the
recorded outputs are in `probes/audit_v1.2/upper/`.

## 9. `peelTube_nonempty_small_n` is a `sorry` whose statement is false

`LeanMn/LowerBound/SK/HammingTube.lean`, lines 173 to 177.

```lean
theorem peelTube_nonempty_small_n (gc : GoodCycle sys)
    (hn_lo : 5 ≤ sys.rs.n) (hn_hi : sys.rs.n ≤ 8)
    (hsub : stateProduct sys.rs < 32 * 3 ^ (sys.rs.n - 4)) :
    (peelTube gc).Nonempty := by
  sorry
```

The statement is not an open obligation. It is false at n = 6 and at n = 7.

Counterexample at n = 6: state vector (3,2,3,3,2,2), product 216 < 288, and
the cycle of 23 configurations

```
012110 010110 010010 012010 011010 011210 011200 011201
211201 211200 111200 101200 100200 100000 101000 102000
102200 102100 102110 102111 202111 202110 002110
```

(a configuration is written as the string of its states at processors 0 to
5). Consecutive configurations differ at one processor, the configurations
are distinct, every processor moves, and no context (processor, left state,
own state, right state) receives two values. Take the rule table that sends
each context of the cycle to the value that the cycle gives it and that
leaves every other context unchanged. This is a `System`, and under it every
configuration of the cycle has exactly one privileged processor, so the cycle
has the fields `unique_privileged`, `closed`, `distinct` and `fair` of
`GoodCycle` (`LeanMn/Dijkstra.lean`, line 41). `N_1VC_NG gc`
(`HammingTube.lean`, line 104) has 106 configurations, and the forced moves
of `detOf gc` (`LeanMn/LowerBound/SK/Forcing.lean`, line 63) between them
form an acyclic graph. The iterated removal of sinks therefore ends with the
empty set, and `peelTube gc` is empty.

A second cycle, at n = 7 on (3,3,2,3,3,2,2) with product 648 < 864, and 17
more at n = 6 and n = 7 are in
`probes/audit_v1.2/detectors/tsided_counterexamples.json`. The script
`tsided_counterexamples.py` of that directory checks all 19 and its output is
`tsided_counterexamples.out`.

This point compares a Python computation with the Lean definitions as read
in the source files. No Lean command was run for it.

Consequences. `sk_nonempty_via_tube_small_n` in the same file applies
`sk_nonempty_of_peelTube` to this declaration, so it rests on a false
statement. The sink kernel `SK gc` of the cycle above is not empty (151 of
193 non-good configurations), so the cycle does not contradict a statement
that only asserts `(SK gc).Nonempty`. The docstrings on lines 16 to 17, 163
to 164 and 181 to 182 call `32·3^(n-4)` and `4·3^(n-2)` "sharp" values of
M_n. `M_n = 32·3^(n-4)` is established for n = 5 and n = 6 only, and
`4·3^(n-2)` is not M_n at n = 9 or n = 10 (point 6).
`peelTube_nonempty_large_n` (line 194 to 198) is false as well: the valid
systems at n = 9 and n = 10 have product below `4·3^(n-2)`, and the good
cycle of a valid system has an empty sink kernel, hence an empty peel.
