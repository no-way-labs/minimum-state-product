# TokenRing

A Lean 4 project with the model of a self-stabilizing token ring and two
systems that refute the lower bound stated in v1.0 of the paper
(`M_n >= 4 * 3^(n-2)` for `n >= 9`; see `../CORRECTION.md`).

This project is separate from the Mathlib formalization in `../lean/`. It
carries its own transcription of the validity predicate, described below.

- Toolchain: `leanprover/lean4:v4.28.0` (file `lean-toolchain`).
- Dependencies: none. The project does not use Mathlib.
- Every finite check is an exact computation in the Lean kernel
  (`decide +kernel`). The proofs contain no `sorry` and no `native_decide`.

## Formal statements

`TokenRing/Model.lean` (270 lines, no imports) holds every definition.

- `IsValidSelfStabilizingSystem gc ms det` says that the rule `det` on the
  alphabet sizes `ms` is a valid self-stabilizing system with good cycle `gc`.
  It is the conjunction of `gc.WellFormed`, `goodCycleForMs`,
  `DetExtendsCycle`, `Liveness`, `MEAtGood`, `Closure`, `Fairness`,
  `Convergence` and `RuleInRange`.
- `HasValidSystem ms` is
  `∃ (gc : GoodCycle) (det : DetFn gc.n), IsValidSelfStabilizingSystem gc ms det`.
- `ClaimedLowerBound` is
  `∀ n, n ≥ 9 → ∀ ms : List Nat, ms.length = n → HasValidSystem ms → listProd ms ≥ 4 * 3 ^ (n - 2)`.
  The theorem `claimedLowerBound_iff` states it with `HasValidSystem` unfolded.

| Statement | Lean name | File |
|---|---|---|
| The system on 9 sites with sizes (2,2,3,4,3,3,3,3,2) is valid | `TokenRing.N9.n9_valid` | `TokenRing/N9Counterexample.lean` |
| Some valid system on 9 sites has product 7776 | `TokenRing.N9.M9_le_7776` | `TokenRing/N9Counterexample.lean` |
| `ClaimedLowerBound` is false, because 7776 < 8748 = 4·3^7 | `TokenRing.N9.claimedLowerBound_false` | `TokenRing/N9Counterexample.lean` |
| The system on 10 sites with sizes (2,2,3,4,3,3,3,3,3,2) is valid | `TokenRing.N10.n10_valid` | `TokenRing/N10Counterexample.lean` |
| Some valid system on 10 sites has product 23328 | `TokenRing.N10.M10_le_23328` | `TokenRing/N10Counterexample.lean` |
| `ClaimedLowerBound` is false, because 23328 < 26244 = 4·3^8 | `TokenRing.N10.claimedLowerBound_false` | `TokenRing/N10Counterexample.lean` |

Not formalised: the quantity M_n (the least product over the valid systems on
n sites) and all lower bounds on it. `M9_le_7776` and `M10_le_23328` are
existence statements.

## Differences from the informal definition

The paper (Section 2, "The six validity properties") calls a system valid when
it has liveness, mutual exclusion, closure, convergence, fairness and
legitimate-state connectedness. Equivalently, its configuration graph has no
sink and exactly one directed cycle, and every site moves on that cycle. The
Lean predicate differs from this in five points.

1. The cycle is an argument. `gc` lists the cycle configurations and the
   movers. "One directed cycle" is stated by three conjuncts: `Closure` (firing
   the recorded mover stays on the list), `MEAtGood` (one privileged site at
   each listed configuration) and `Convergence` (the step relation between
   valid configurations off the list is well-founded). Because the set of valid
   configurations is finite, `Liveness` and the three conjuncts hold for the
   list of a cycle if and only if the configuration graph has no sink and that
   cycle is its only directed cycle. This step is not formalised.
2. `WellFormed` does not ask for distinct configurations. A list that walks the
   same cycle twice also satisfies the predicate. The two cycles here list each
   configuration once (lengths 64 and 71).
3. `RuleInRange` is a separate conjunct: on triples of valid configurations the
   rule returns a value below `ms[i]`.
4. A rule is a total function `Nat → List Nat → Nat`. The predicate constrains
   it only at sites `i < n` and on triples of valid configurations. The two
   rules here return the current value outside their tables.
5. `ClaimedLowerBound` ranges over all lists of natural numbers and does not
   assume `m_i ≥ 2`. Both systems have `m_i ≥ 2` at every site.

The same two systems are also accepted by the paper's Python verifier
(`../docs/verify_witnesses.py`) and by an independent graph verifier; run
`python3 ../probes/satlab/verify_new_witnesses.py`.

## Proof method

Each counterexample file holds the data of one system: the alphabet sizes, the
good cycle, the rule table and a rank table.

- The conjuncts that mention only the cycle are Bool checks over the cycle
  configurations.
- `RuleInRange` follows from a check of the rule table.
- `Liveness` and `Convergence` follow from one pass over all valid
  configurations: 7776 for n = 9 and 23328 for n = 10. `enumerateConfigs` lists
  them, and `mem_enumerateConfigs_of_valid` proves that the list is complete.
  The pass checks that every configuration has a privileged site, and that
  every move from a configuration off the cycle increases the rank.
- The pass is split into 144 theorems (n = 9) or 432 theorems (n = 10), so that
  the kernel frees its caches between them. `set_option Elab.async false` keeps
  each file on one thread.

## Check

Run from this directory:

```
lake build TokenRing.Model
lake build TokenRing.N9Counterexample
lake build TokenRing.N10Counterexample
```

Each command runs one `lean` process on one thread. A plain `lake build` proves
the same theorems, but it checks the two counterexample modules at the same
time. To check a file again without changing the build outputs, run
`lake env lean TokenRing/N9Counterexample.lean`.

Each counterexample module ends with three `#print axioms` commands. The n = 9
build prints:

```
'TokenRing.N9.n9_valid' depends on axioms: [propext, Quot.sound]
'TokenRing.N9.M9_le_7776' depends on axioms: [propext, Quot.sound]
'TokenRing.N9.claimedLowerBound_false' depends on axioms: [propext, Quot.sound]
```

The n = 10 build prints the same three lines for `TokenRing.N10.n10_valid`,
`TokenRing.N10.M10_le_23328` and `TokenRing.N10.claimedLowerBound_false`.

## Measurements

One run of each command on 2026-11-29, on an Apple-silicon laptop (arm64,
macOS 15.8.2) with Lean 4.28.0. Time and peak memory come from zsh `time`
(`%E` and `%M`) around the command.

| Command | Configurations | Wall time | Peak memory | Axioms |
|---|---|---|---|---|
| `lake build TokenRing.Model` | | 2 s | 0.39 GB | |
| `lake build TokenRing.N9Counterexample` | 7776 | 95 s | 0.79 GB | `propext`, `Quot.sound` |
| `lake build TokenRing.N10Counterexample` | 23328 | 318 s | 1.06 GB | `propext`, `Quot.sound` |

## Inputs and regeneration

The two counterexample files are generated. Do not edit them by hand.

| Witness | sha256 |
|---|---|
| `../witnesses/witness_n9_p7776.json` | `ae1d2f78266f54808e5d73fa675b2e597145e68068a1ad4be8841402e80a8ae3` |
| `../witnesses/witness_n10_p23328.json` | `7eb557a20160078e34b3ae9b2d18d57a000d7435cb3f8a58fbca510e0769e0a0` |

`python3 ../probes/satlab/gen_lean_counterexample.py` writes both files again, byte
for byte. Before it writes a file, the generator checks the witness with
`sat_valid_system.verify` and evaluates every Lean check in Python.

For one witness, pass `--witness W.json --out F.lean`, and `--tag T` to choose
the suffix of the names (`ms<T>`, `gc<T>`, `det<T>`, namespace `N<T>`). The
options `--big native --prefix 0` give a variant for debugging that checks the
pass with `native_decide` in a few seconds; it adds the axioms
`Lean.ofReduceBool` and `Lean.trustCompiler`.
