# TokenRing

A Lean 4 project with the model of a self-stabilizing token ring, one
kernel-checked valid system for each upper bound of the paper (n = 3 to 10), and
two systems that refute the lower bound claimed in version 1.0 of the paper
(its conjecture M_n ≥ 4·3^(n-2) for n ≥ 9).

- Toolchain: `leanprover/lean4:v4.36.0` (file `lean-toolchain`).
- Dependencies: none. The project does not use Mathlib.
- Every finite check is an exact computation in the Lean kernel
  (`decide +kernel`). The proofs contain no `sorry` and no `native_decide`.
- Axioms: on Lean 4.36.0, `#print axioms` reports `[propext, Quot.sound]` for
  every theorem of the project. Lean 4.36.0 has built all 26 modules and the
  root module from the current sources on a Linux machine, and the log is in
  `linux_check_logs/` (sections Check and Measurements).
- `TokenRing/Challenge.lean` states 23 theorems with `sorry` in place of
  their proofs, for `lake comparator`. No other module imports it.
- Every existence statement fixes the number of sites.

The Mathlib formalization of the paper (`../lean/LeanMn`) is a
separate project with its own predicate `valid`. No theorem here refers to it.

## Formal statements

`TokenRing/Model.lean` (273 lines, no imports) holds every definition.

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

An upper bound is an existence statement with numerals for `n` and `P`:

```
∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = P
```

The conjunct `ms.length = n` fixes the number of sites, because
`goodCycleForMs` contains `gc.n = ms.length`.

### Collected statements

`TokenRing/UpperBounds.lean` imports one witness module for each of its
statements and proves 25 theorems. `TokenRing/UpperBoundsClb.lean` imports the
CLB modules and proves the six theorems `strip_clb_n`. The theorems of both
files are in the namespace `TokenRing.UpperBounds`.

| Statement | Lean name |
|---|---|
| For n = 3, ..., 10, some valid system on n sites has product 8, 24, 96, 288, 864, 2592, 7776, 23328 | `upper_bound_3`, ..., `upper_bound_10` |
| The conjunction of these eight statements | `upper_bounds` |
| For n = 4, ..., 10, some valid system on n sites has product `4 * 3 ^ (n - 2)` | `strip_4`, ..., `strip_10` |
| The same for every n with 4 ≤ n ≤ 10, as one statement with n as a variable | `strip_all` |
| For n = 4, ..., 10, `HasValidSystem [2, 3, ..., 3, 2]` with the list of length n written out | `strip_sizes_4`, ..., `strip_sizes_10` |
| For n = 5, ..., 10, the statement of `strip_n` again, proved from the CLB rule | `strip_clb_5`, ..., `strip_clb_10` (file `UpperBoundsClb.lean`) |
| Some valid system on 4 sites has product 32 | `n4_product_32` |

The theorems `strip_n` and `strip_sizes_n` come from the CUP-2 rule on the
ternary strip (2,3,...,3,2). The products in the first row are the least
products among the systems of this project.

### Witness modules

Each witness module `TokenRing/<Module>.lean` holds one system on k sites and
proves two theorems about it.

- `n<k>_valid : IsValidSelfStabilizingSystem gc<k> ms<k> det<k>`.
- `M<k>_le_<P>`, the existence statement above for n = k and the product P of
  the system. The name reads "M_k ≤ P".

The two counterexample modules also prove
`claimedLowerBound_false : ¬ ClaimedLowerBound`, because 7776 < 8748 = 4·3^7
and 23328 < 26244 = 4·3^8.

| Module | n | Alphabet sizes | Product | Cycle length | Existence theorem |
|---|---|---|---|---|---|
| `Small3` | 3 | (2,2,2) | 8 | 6 | `TokenRing.Small3.M3_le_8` |
| `Small4` | 4 | (2,2,2,3) | 24 | 16 | `TokenRing.Small4.M4_le_24` |
| `Small4P32` | 4 | (2,2,2,4) | 32 | 12 | `TokenRing.Small4P32.M4_le_32` |
| `Absorber5` | 5 | (2,2,2,3,4) | 96 | 18 | `TokenRing.Absorber5.M5_le_96` |
| `Absorber6` | 6 | (2,2,2,4,3,3) | 288 | 35 | `TokenRing.Absorber6.M6_le_288` |
| `Absorber7` | 7 | (3,2,2,2,3,4,3) | 864 | 52 | `TokenRing.Absorber7.M7_le_864` |
| `Absorber8` | 8 | (2,2,3,4,3,3,2,3) | 2592 | 55 | `TokenRing.Absorber8.M8_le_2592` |
| `N9Counterexample` | 9 | (2,2,3,4,3,3,3,3,2) | 7776 | 64 | `TokenRing.N9.M9_le_7776` |
| `N10Counterexample` | 10 | (2,2,3,4,3,3,3,3,3,2) | 23328 | 71 | `TokenRing.N10.M10_le_23328` |
| `StripCup2_4`, ..., `StripCup2_10` | 4, ..., 10 | (2,3,...,3,2) | 36, 108, 324, 972, 2916, 8748, 26244 | 10, 13, 16, 19, 22, 25, 28 | `TokenRing.StripCup2_4.M4_le_36`, ..., `TokenRing.StripCup2_10.M10_le_26244` |
| `StripClb5`, ..., `StripClb10` | 5, ..., 10 | (2,3,...,3,2) | 108, 324, 972, 2916, 8748, 26244 | 13, 16, 19, 22, 25, 28 | `TokenRing.StripClb5.M5_le_108`, ..., `TokenRing.StripClb10.M10_le_26244` |

For n = 5, ..., 10 the CLB rule table and the CUP-2 rule table differ in n - 4
of their 27n - 48 entries.

Not formalised: the quantity M_n (the least product over the valid systems on
n sites), every lower bound on it, and the claim that a product in the tables
is least. The CUP-2 and CLB rules are checked for the listed n only, one
module for each n.

## Differences from the informal definition

`../probes/satlab/README.md` (section The encoding) calls a rule family valid
when its configuration graph has no sink and exactly one directed cycle, and every site moves on that cycle. The
Lean predicate differs from this in six points.

1. The cycle is an argument. `gc` lists the cycle configurations and the
   movers. "One directed cycle" is stated by three conjuncts: `Closure` (firing
   the recorded mover stays on the list), `MEAtGood` (one privileged site at
   each listed configuration) and `Convergence` (the step relation between
   valid configurations off the list is well-founded). Because the set of valid
   configurations is finite, `Liveness` and the three conjuncts hold for the
   list of a cycle if and only if the configuration graph has no sink and that
   cycle is its only directed cycle. This step is not formalised.
2. `WellFormed` does not ask for distinct configurations. A list that walks the
   same cycle twice also satisfies the predicate. Every cycle here lists each
   configuration once.
3. `RuleInRange` is a separate conjunct: on triples of valid configurations the
   rule returns a value below `ms[i]`.
4. A rule is a total function `Nat → List Nat → Nat`. The predicate constrains
   it only at sites `i < n` and on triples of valid configurations. The rules
   here return the current value outside their tables.
5. `ClaimedLowerBound` ranges over all lists of natural numbers and does not
   assume `m_i ≥ 2`. Every system here has `m_i ≥ 2` at every site.
6. For the CUP-2 rule, the docstring of `../probes/cup2_theorem.py`
   counts (n+2)(n+3)/2 - 5 good configurations: the 3n - 2 configurations of
   the cycle and n(n-1)/2 tail configurations. Here `gc` holds the cycle
   configurations only, and `Convergence` covers the tails.

The definitions were ported from an earlier development project with the same
meaning. They were compared by reading with the model section of the
development notes, which states the definition quoted above, on 2026-11-29,
after the proofs were written. They were not compared with the text of the
paper.

## Proof method

Each witness module holds the data of one system: the alphabet sizes, the good
cycle, the rule table and a rank table.

- The conjuncts that mention only the cycle are Bool checks over the cycle
  configurations.
- `RuleInRange` follows from a check of the rule table.
- `Liveness` and `Convergence` follow from one pass over all valid
  configurations. Their number is the product of the alphabet sizes.
  `enumerateConfigs` lists them, and `mem_enumerateConfigs_of_valid` proves
  that the list is complete. The pass checks that every configuration has a
  privileged site, and that every move from a configuration off the cycle
  increases the rank.
- The generator splits the pass by the values of the leading sites into
  theorems of at most 64 configurations, so that the kernel frees its caches
  between them. The table under Measurements gives the number of theorems.
  `set_option Elab.async false` keeps each file on one thread.

The two summary modules prove their theorems from the existence theorems of
the witness modules. Their only computations are `decide` on equalities such
as `36 = 4 * 3 ^ (4 - 2)`.

## Check

Run from this directory:

```
lake build TokenRing.Model
for m in Small3 Small4 Small4P32 Absorber5 Absorber6 Absorber7 Absorber8 \
    StripCup2_4 StripCup2_5 StripCup2_6 StripCup2_7 StripCup2_8 StripCup2_9 \
    StripCup2_10 N9Counterexample N10Counterexample UpperBounds \
    StripClb5 StripClb6 StripClb7 StripClb8 StripClb9 StripClb10 UpperBoundsClb
do lake build TokenRing.$m; done
```

Each `lake build` command runs one `lean` process on one thread. A plain
`lake build` proves the same theorems, but it checks several witness modules
at the same time. To check a file again without changing the build outputs,
run `lake env lean TokenRing/N9Counterexample.lean`.

`lake build TokenRing.Challenge` checks the challenge module on its own. It
prints 23 warnings ``declaration uses `sorry` ``, one for each statement.

### Axioms

Each witness module ends with a `#print axioms` command for each of its main
theorems, and each summary module ends with one for each of its theorems.
The sources hold 77 such commands: two in each of the 20 witness modules with
at most 10 sites other than the two counterexample modules, three in each of
`N9Counterexample` and `N10Counterexample`, 25 in `UpperBounds` and 6 in
`UpperBoundsClb`. In the Linux build with Lean 4.36.0
(`linux_check_logs/01_build.txt`) every line `depends on axioms` names the two
axioms `propext` and `Quot.sound` and no other. The log holds 200 such lines,
because Lake prints the stored output of the imported modules again in the
builds of `UpperBounds`, `UpperBoundsClb` and the root module. The `Absorber8`
build prints:

```
'TokenRing.Absorber8.n8_valid' depends on axioms: [propext, Quot.sound]
'TokenRing.Absorber8.M8_le_2592' depends on axioms: [propext, Quot.sound]
```

On Lean 4.28.0 every build of the first table under Measurements printed the
same two axioms.

For the sources as they were on Lean 4.28.0, Lean 4.36.0 reports
`[propext, Classical.choice, Quot.sound]`, because of one proof in Lean's core
library. The instance `List.instDecidableMemOfLawfulBEq` of
`Decidable (x ∈ l)` takes a proof of `LawfulBEq`. For `Nat`, Lean 4.36.0 finds
`Std.LawfulBEqOrd.lawfulBEq` applied to `Nat.instLawfulEqOrd`, and
`Nat.instLawfulEqOrd` depends on `Classical.choice` through
`Nat.instTransOrd`, `lt_iff_not_gt_and_ne_of_antisymm_of_total_of_not_le` and
`Classical.not_not`. This proof entered the project in two places, and one
change of proof at each place removed it.

1. In each witness module, the checks `closure_ok` and `fair_ok` and the
   function `stepChk` contain `decide (x ∈ l)`. Each witness module now
   declares two local instances with high priority,
   `lawfulBEqNat : LawfulBEq Nat` and
   `lawfulBEqListNat : LawfulBEq (List Nat)`, proved from `DecidableEq`. The
   text of the checks did not change, and their elaborated terms differ from
   the earlier ones only in the proof of `LawfulBEq`, which the kernel does
   not evaluate.
2. In `mem_enumerateConfigs` (`Model.lean`), `omega` closed a case whose goal
   is a list membership. `omega` argues by contradiction and takes a
   `Decidable` instance of the goal to do this, and `Nat.succ_ne_zero` now
   closes the case in its place.

No definition of `Model.lean` and no statement of a main theorem changed.

## Challenge and comparator

Lean 4.35 and later provide `lake check` and `lake comparator`, two commands
that check a project from outside its build.

### The challenge

`TokenRing/Challenge.lean` (142 lines) imports `TokenRing.Model` and nothing
else. It states 23 theorems, each with `sorry` in place of its proof, and it
holds no witness data.

| Statement | Names, in the namespace `TokenRing` |
|---|---|
| For n = 3, ..., 10, some valid system on n sites has product 8, 24, 96, 288, 864, 2592, 7776, 23328 | `UpperBounds.upper_bound_3`, ..., `UpperBounds.upper_bound_10` |
| For n = 4, ..., 10, some valid system on n sites has product `4 * 3 ^ (n - 2)` | `UpperBounds.strip_4`, ..., `UpperBounds.strip_10` |
| The statements of `strip_5`, ..., `strip_10` again, under the names of the proofs from the CLB rule | `UpperBounds.strip_clb_5`, ..., `UpperBounds.strip_clb_10` |
| `¬ ClaimedLowerBound` | `N9.claimedLowerBound_false`, `N10.claimedLowerBound_false` |

Each statement has the text that it has in `UpperBounds.lean`,
`UpperBoundsClb.lean` or the counterexample modules. To see what the project
claims, read `Model.lean` and `Challenge.lean`. The root module `TokenRing`
does not import the challenge module, and therefore `lake build` and
`lake check` leave it out.

`comparator.json` names `TokenRing.Challenge` as the challenge module, the
root module `TokenRing` as the solution module, the 23 theorems, and the
permitted axioms `propext` and `Quot.sound`, without `Classical.choice`.

### What the commands establish

`lake comparator --help` describes the command in one sentence: "Establishes
that every named theorem in the solution proves the same statement as the
challenge, uses no axiom outside the permitted list, and is accepted by the
kernel." The command builds and exports the challenge module and the solution
module. It requires that each named theorem has the same type in both exports
and that every declaration used in a challenge statement is the same in the
solution. Here these declarations are the definitions of `Model.lean`, which
both modules import, and declarations of Lean's core library.

`lake check --help` says: "Builds the default build targets, exports them, and
replays the result through the kernel, erroring on any use of non-standard
axioms." The default target is the root module `TokenRing` with all its
imports. `lake check` permits `propext`, `Quot.sound` and `Classical.choice`.
Its output line `Uses axioms:` covers the whole export, which includes Lean's
core library, and it therefore lists `Classical.choice` for this project as
well. The checks that the theorems of this project do not depend on
`Classical.choice` are the `#print axioms` lines of the builds and the
permitted axioms of `comparator.json`.

With `--paranoid`, both commands "also run all external checkers bundled with
Lean besides Lean's own kernel: `leanchecker-paranoid`, `lean4lean`, `nanoda`,
`con-leche` and `con-ron`".

### Commands

On Linux, from this directory:

```
lake check --paranoid
lake comparator --paranoid
```

Both commands build and export inside a `bwrap` sandbox. The help text says:
"`bubblewrap` is required, and needs either unprivileged user namespaces or to
be installed setuid root." `git` and `env` must be on `PATH`. Exit code 0
means accepted, 1 means rejected or a failed build, and 2 means that the
command could not start. On macOS both commands stop with exit code 2 and the
message "sandboxes the code it checks with `bwrap`, which needs Linux
namespaces".

On any platform, without the sandbox:

```
lake check --inadvisably-no-sandbox --paranoid
lake comparator --inadvisably-no-sandbox --paranoid
```

The help text says of `--inadvisably-no-sandbox`: "disable the built-in
sandbox. This can compromise the result fully and is only advised for expert
users." A run with this option starts with the line
`WARNING: Sandbox disabled, this run is not trustworthy.`

Both commands build the modules that are not built yet, and Lake builds
several modules at the same time. To have one `lean` process at a time, first
build the modules with the loop above, and then run `lake build` and
`lake build TokenRing.Challenge`.

### Results

`CHECK_ON_LINUX.md` lists the commands that run both on the full project on a
Linux machine. On 2026-11-29 and 2026-11-30 both ran there in their sandbox,
on one core, and both ended with exit code 0. The six checkers accepted the
project under `lake check --paranoid` in 4 h 47 min of wall time. Under
`lake comparator --paranoid` they accepted it in 4 h 26 min, and the command
printed `Your solution is okay!` for the 23 theorems of `comparator.json`.
`lean4lean` reports 64128 checked declarations in the first run and 7055 in
the second. The outputs are `linux_check_logs/02_check_paranoid.txt` and
`linux_check_logs/03_comparator_paranoid.txt`, next to the build log of the
full project.

On 2026-11-29 the commands without the sandbox ran on the laptop of the
Measurements section, on a copy of the project reduced to the 10 witness
modules with at most 6 sites. The reduced `comparator.json` names 9 of the 23
theorems: `upper_bound_3`, ..., `upper_bound_6`, `strip_4`, `strip_5`,
`strip_6`, `strip_clb_5` and `strip_clb_6`. The modules were built before the
runs, and the times below are those of the export and the checkers.

| Command | Result | Wall time | Peak memory |
|---|---|---|---|
| `lake comparator --inadvisably-no-sandbox` | accepted by Lean's kernel | 8 s | not recorded |
| `lake comparator --inadvisably-no-sandbox --paranoid` | accepted by the six checkers | 50 s | 0.95 GB |
| `lake check --inadvisably-no-sandbox` | accepted by Lean's kernel | 90 s | 1.24 GB |
| `lake check --inadvisably-no-sandbox --paranoid` | accepted by the six checkers | 376 s | 1.84 GB |

`lake check` exports Lean's core library with the project, and
`lake comparator` exports what the named theorems use: `lean4lean` reports
59195 checked declarations in the first case and 2128 in the second. In the
`lake check` runs, `nanoda` prints
`Skipped exported but unpermitted axioms ["sorryAx"]`. The export contains the
declaration of `sorryAx` from the core library, and the line
`Uses axioms: Classical.choice, propext, Quot.sound` shows that no exported
declaration uses it.

The comparator rejected each of four changes to the reduced copy with exit
code 1. The runs of this section on the reduced copy, their times and the four
rejections are recorded here only: the repository holds no output of them.

| Change | Message |
|---|---|
| Challenge: the product 96 of `upper_bound_5` replaced by 95 | `Challenge and solution theorem statement do not match: 'TokenRing.UpperBounds.upper_bound_5'` |
| Solution: `upper_bound_3` proved by `sorry` | `Illegal axiom detected: 'sorryAx'` |
| Solution: `upper_bound_4` proved from a new axiom `cheat : False` | `Illegal axiom detected: 'TokenRing.UpperBounds.cheat'` |
| Solution: `upper_bound_6` proved through `Classical.em` | `Illegal axiom detected: 'Classical.choice'` |

## Measurements

The first table is from Lean 4.28.0, before the move to Lean 4.36.0 and before
the two changes of proof described under Axioms. It has one run of each
command on 2026-11-29, on an Apple-silicon laptop (8 cores, 24 GB, macOS).
Each command ran as
`/usr/bin/time -l nice -n 10 lake build TokenRing.<Module>`. Wall time is the
`real` value, and peak memory is the `maximum resident set size` in GB (10^9
bytes). An earlier run on this laptop took 95 s for `N9Counterexample` and
318 s for `N10Counterexample`.

| Module | Configurations | Theorems in the pass | Wall time | Peak memory | Axioms |
|---|---|---|---|---|---|
| `Model` |  |  | 0.4 s | 0.40 GB |  |
| `Small3` | 8 | 1 | 0.5 s | 0.40 GB | `propext`, `Quot.sound` |
| `Small4` | 24 | 1 | 0.8 s | 0.43 GB | `propext`, `Quot.sound` |
| `Small4P32` | 32 | 1 | 0.8 s | 0.44 GB | `propext`, `Quot.sound` |
| `Absorber5` | 96 | 2 | 2.9 s | 0.50 GB | `propext`, `Quot.sound` |
| `Absorber6` | 288 | 8 | 4.0 s | 0.51 GB | `propext`, `Quot.sound` |
| `Absorber7` | 864 | 24 | 12 s | 0.58 GB | `propext`, `Quot.sound` |
| `Absorber8` | 2592 | 48 | 43 s | 0.69 GB | `propext`, `Quot.sound` |
| `StripCup2_4` | 36 | 1 | 0.7 s | 0.45 GB | `propext`, `Quot.sound` |
| `StripCup2_5` | 108 | 2 | 1.3 s | 0.51 GB | `propext`, `Quot.sound` |
| `StripCup2_6` | 324 | 6 | 4.6 s | 0.56 GB | `propext`, `Quot.sound` |
| `StripCup2_7` | 972 | 18 | 17 s | 0.62 GB | `propext`, `Quot.sound` |
| `StripCup2_8` | 2916 | 54 | 62 s | 0.68 GB | `propext`, `Quot.sound` |
| `StripCup2_9` | 8748 | 162 | 260 s | 0.80 GB | `propext`, `Quot.sound` |
| `StripCup2_10` | 26244 | 486 | 898 s | 1.12 GB | `propext`, `Quot.sound` |
| `N9Counterexample` | 7776 | 144 | 151 s | 0.77 GB | `propext`, `Quot.sound` |
| `N10Counterexample` | 23328 | 432 | 505 s | 0.96 GB | `propext`, `Quot.sound` |
| `UpperBounds` |  |  | 1.5 s | 0.40 GB | `propext`, `Quot.sound` |
| `StripClb5` | 108 | 2 | 1.9 s | 0.51 GB | `propext`, `Quot.sound` |
| `StripClb6` | 324 | 6 | 4.7 s | 0.56 GB | `propext`, `Quot.sound` |
| `StripClb7` | 972 | 18 | 15 s | 0.62 GB | `propext`, `Quot.sound` |
| `StripClb8` | 2916 | 54 | 52 s | 0.67 GB | `propext`, `Quot.sound` |
| `StripClb9` | 8748 | 162 | 160 s | 0.80 GB | `propext`, `Quot.sound` |
| `StripClb10` | 26244 | 486 | not built | | |
| `UpperBoundsClb` |  |  | not built | | |

Lean 4.28.0 did not check the modules marked "not built" and the root module
`TokenRing`. `StripClb10` has the size of `StripCup2_10`.

The second table is from Lean 4.36.0 with the current sources. It has one run
of each command on 2026-11-29, on one core of an x86-64 machine with 16 GB of
memory under Linux, as
`/usr/bin/time -v taskset -c 0 nice -n 19 lake build TokenRing.<Module>`, in
the order of `CHECK_ON_LINUX.md`; the last command is `lake build`, which
builds the root module. The values are read from
`linux_check_logs/01_build.txt`: wall time is the elapsed time that GNU `time`
reports, and peak memory is its maximum resident set size in GB (10^9 bytes).
The column "Axiom lines" is the number of lines `depends on axioms` in the
output of the command, each of which names `[propext, Quot.sound]`. Every
command ended with exit code 0.

| Command | Wall time | Peak memory | Axiom lines |
|---|---|---|---|
| `Model` | 1.7 s | 0.51 GB | 0 |
| `Small3` | 0.9 s | 0.51 GB | 2 |
| `Small4` | 1.2 s | 0.51 GB | 2 |
| `Small4P32` | 1.2 s | 0.52 GB | 2 |
| `Absorber5` | 2.0 s | 0.55 GB | 2 |
| `Absorber6` | 5.0 s | 0.55 GB | 2 |
| `Absorber7` | 14.0 s | 0.61 GB | 2 |
| `Absorber8` | 43.0 s | 0.67 GB | 2 |
| `StripCup2_4` | 1.1 s | 0.52 GB | 2 |
| `StripCup2_5` | 1.9 s | 0.55 GB | 2 |
| `StripCup2_6` | 4.7 s | 0.58 GB | 2 |
| `StripCup2_7` | 14.5 s | 0.62 GB | 2 |
| `StripCup2_8` | 48.5 s | 0.69 GB | 2 |
| `StripCup2_9` | 167.4 s | 0.79 GB | 2 |
| `StripCup2_10` | 580.8 s | 1.06 GB | 2 |
| `N9Counterexample` | 141.7 s | 0.75 GB | 3 |
| `N10Counterexample` | 474.5 s | 1.01 GB | 3 |
| `UpperBounds` | 0.7 s | 0.52 GB | 59 |
| `StripClb5` | 2.0 s | 0.55 GB | 2 |
| `StripClb6` | 4.7 s | 0.58 GB | 2 |
| `StripClb7` | 14.4 s | 0.62 GB | 2 |
| `StripClb8` | 48.2 s | 0.68 GB | 2 |
| `StripClb9` | 165.7 s | 0.77 GB | 2 |
| `StripClb10` | 571.0 s | 1.05 GB | 2 |
| `UpperBoundsClb` | 0.5 s | 0.50 GB | 18 |
| `Challenge` | 0.6 s | 0.50 GB | 0 (23 warnings for `sorry`) |
| `lake build` (root module) | 0.4 s | 0.51 GB | 77 |

The 27 commands took 2312 s of wall time together. The builds of
`UpperBounds`, `UpperBoundsClb` and the root module print the stored output
of the modules that they import again, which gives 59 = 25 + 34,
18 = 6 + 12 and 77 lines; the 200 lines of the log come from the 77
`#print axioms` commands of the sources.

## Inputs and regeneration

The witness modules, the two summary modules, `TokenRing/Challenge.lean` and
`comparator.json` are generated. Do not edit them by hand. The witness files
are in `../witnesses/`, and the field `provenance` of each file names its
source.

| Witness | Source | sha256 |
|---|---|---|
| `witness_n3_p8.json` | `sat_valid_system.py 2,2,2 --rules` with kissat 4.0.4 | `702273aa2b4b904229cf4287430a8cc5d84e0862a035d29b087bb5a455ce7427` |
| `witness_n4_p24.json` | paper2 `docs/verify_witnesses.py`, `witness_n4opt` | `2367cd581ad825ba7311e78a7390c1bd0ea14d4654ad766b050baa7c26777ec5` |
| `witness_n4_p32.json` | paper2 `docs/verify_witnesses.py`, `witness_n4` | `d890c0a5bc905f84f601cd82d23ffbef4c0ca453e3eaef5b58d61e4b4f161c3a` |
| `witness_n5_p96.json` | paper2 `docs/verify_witnesses.py`, `witness_n5` | `f2ae0a90777029eef3bf880343973b298782f6cdc07233ba61010be417ce8dbe` |
| `witness_n6_p288.json` | paper2 `docs/verify_witnesses.py`, `witness_n6` | `56619fdaea5fcd4217b939766fa34ca06f656f1729c8124daf2cbdcc2f66ef72` |
| `witness_n7_p864.json` | paper2 `docs/verify_witnesses.py`, `witness_n7` | `0ac88f1e3f0868cad1392dc9dc09237ba447f00172ea03341f0d919453517eef` |
| `witness_n8_p2592.json` | paper2 `docs/verify_witnesses.py`, `witness_n8` | `ebfb1584ba6b20769a874c0967e4011e763e81cb61c52767fabe087569cf8d52` |
| `witness_n9_p7776.json` | seeded SAT search (`seeded_core.py`) | `241f5c50f7f66cb6328e5f0b947234a5585fe91f07378ff1a4b6bae900e7608d` |
| `witness_n10_p23328.json` | seeded SAT search | `409a0548588e6142b2cf6466a86a04acd71cca271a1d222fc8b259e925c04cfe` |
| `strip_cup2_n4.json` | paper2 `probes/cup2_theorem.py`, `build_system(4)` | `6996e3cc377b9070bbb52e03def186c273384604f225b244ceb275c9c224993d` |
| `strip_cup2_n5.json` | `build_system(5)` | `3669652bbd14a4f71695f3dab1d6aa3bb973c2deb3652b8d54c1ec3a122b5cdf` |
| `strip_cup2_n6.json` | `build_system(6)` | `61929c07fe185df3fdc0fd8ef580177f7d6bce644352d04e55bf5cbfae3184b3` |
| `strip_cup2_n7.json` | `build_system(7)` | `9d25031987a35cc7e4579fbb70c3c6b116c38deb0489c302a36487f74d1734ca` |
| `strip_cup2_n8.json` | `build_system(8)` | `cf8ae5278ed79ee08165aae4af04b4cdf9907f01d2a91b31268c19ef69d05cca` |
| `strip_cup2_n9.json` | `build_system(9)` | `249ae9f45ac2c942da6583609296a063388bf86f0171ec2e5afcffe308157013` |
| `strip_cup2_n10.json` | `build_system(10)` | `665e4090035b994cdf52294e9746304be63d7dd1219c5946d11fb8984492e0c8` |
| `strip_clb_n5.json` | paper2 `probes/strip_cycle_stats.py`, `build_clb(5)` | `206eb2d4cc8f0c247fb852119e4ae64687565052a26efb58b8c459498a72ab13` |
| `strip_clb_n6.json` | `build_clb(6)` | `28e471bb84fe66dbfe0499899061f22a85293eeafefa43a50edfef5c304f3cf8` |
| `strip_clb_n7.json` | `build_clb(7)` | `be238f4d855506db86c08affc95b835adb830c3adfce11b3615e3db3ea0e6c31` |
| `strip_clb_n8.json` | `build_clb(8)` | `6ef9421dd8bd981794f2daf8a395ab8ad0277c166bec916c89bf963621b94333` |
| `strip_clb_n9.json` | `build_clb(9)` | `79abee09e836ddfe5ff1b49e006b2a92f11f598c3eccaa37cd1ffcfbdd4e57b5` |
| `strip_clb_n10.json` | `build_clb(10)` | `132b79c6de656442d4620030d7b58c4190b0b90e6525f79a07f6c0d0f526dd59` |

The `docs/` and `probes/` paths are relative to the root of the repository.
In the table and in the field `provenance`, `paper2` is the working name of
this paper's project. The generated files name their generator
`satlab/gen_lean_counterexample.py`; the file is
`probes/satlab/gen_lean_counterexample.py`.

`python3 ../probes/satlab/make_upper_bound_witnesses.py` writes the 20 files other
than the n = 9 and n = 10 witnesses again. It writes a file only if the system
passes two verifiers: `sat_valid_system.verify` and `verify` of
`docs/verify_witnesses.py`. For each n it compares the CLB table with the rule
of `probes/clb_generalize_n.py`, and for n = 9 with the table of
`probes/clb_witness_8748.py`.

`python3 ../probes/satlab/gen_lean_counterexample.py` writes the two counterexample
files again, byte for byte. With `--upper-bounds` it writes the other 20
witness modules, the two summary modules, `TokenRing/Challenge.lean` and
`comparator.json` again, byte for byte. With `--out-dir DIR` it writes to
`DIR/TokenRing/` and `DIR/comparator.json` and leaves this directory unchanged.
Before it writes a
witness module, the generator checks the witness with `sat_valid_system.verify`
and evaluates every Lean check in Python. It emits `claimedLowerBound_false`
only for a witness with n ≥ 9 and product below 4·3^(n-2). It writes each
statement of `Challenge.lean` with the text that the statement has in the
solution.

For one witness, pass `--witness W.json --out F.lean`. The option `--tag T`
sets the suffix of the names (`ms<T>`, `gc<T>`, `det<T>`), and `--namespace NS`
sets the namespace (default `N<T>`). The options `--big native --prefix 0` give
a variant for debugging that checks the pass with `native_decide` in a few
seconds. That variant adds the axioms `Lean.ofReduceBool` and
`Lean.trustCompiler`.
