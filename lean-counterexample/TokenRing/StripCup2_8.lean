/-
  TokenRing.StripCup2_8

  A valid self-stabilizing system on `n = 8` sites.

  Alphabet sizes `ms8 = [2, 3, 3, 3, 3, 3, 3, 2]`, product 2916 = 4 * 3 ^ 6.
  Good cycle of length 22.

  Main statements:
    * `n8_valid : IsValidSelfStabilizingSystem gc8 ms8 det8`
    * `M8_le_2916 :
        ∃ ms, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2916`

  GENERATED FILE.  Data source: `witnesses/strip_cup2_n8.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripCup2_8, tag 8, small kernel, big kernel, prefix 4).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det8` is a total `DetFn 8` given by lookup in `tbl8`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      22 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 2916 valid
      configurations (`enumerateConfigs ms8`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk8`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk8 y < rk8 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 4 sites into 54 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace StripCup2_8

-- Checks over the cycle configurations and over the rule table.
local macro "small_check" : tactic => `(tactic| decide +kernel)
-- The pass over all configurations.
local macro "big_check" : tactic => `(tactic| decide +kernel)

-- `decide (x ∈ l)` takes a proof of `LawfulBEq`.  The proof that Lean 4.36
-- finds for `Nat` (`Std.LawfulBEqOrd.lawfulBEq` with `Nat.instLawfulEqOrd`)
-- depends on `Classical.choice`.  The two instances below are proved from
-- `DecidableEq` and take precedence, so that the checks of this file depend
-- on `propext` and `Quot.sound` only.
local instance (priority := high) lawfulBEqNat : LawfulBEq Nat where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
local instance (priority := high) lawfulBEqListNat : LawfulBEq (List Nat) :=
  List.instLawfulBEq

/-! ## Data (generated from the witness file) -/

/-- Alphabet sizes; the product is 2916. -/
def ms8 : List Nat := [2, 3, 3, 3, 3, 3, 3, 2]

/-- The 22 configurations of the good cycle, in cycle order. -/
def cyc8 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 2, 2, 2, 1],
  [1, 1, 1, 2, 2, 2, 2, 1],
  [1, 1, 2, 2, 2, 2, 2, 1],
  [1, 2, 2, 2, 2, 2, 2, 1],
  [0, 2, 2, 2, 2, 2, 2, 1],
  [0, 0, 2, 2, 2, 2, 2, 1],
  [0, 0, 0, 2, 2, 2, 2, 1],
  [0, 0, 0, 0, 2, 2, 2, 1],
  [0, 0, 0, 0, 0, 2, 2, 1],
  [0, 0, 0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 0, 0, 0, 1]
]

/-- `mov8[t]` is the site that moves between `cyc8[t]` and `cyc8[t + 1]`. -/
def mov8 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7]

/-- The good cycle. -/
def gc8 : GoodCycle := { configs := cyc8, movers := mov8, n := 8 }

/-- Rule table: `tbl8[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 8).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl8 : List (List (List (List Nat))) := [
  -- site 0: a < 2, x < 2, b < 3
  [[[1, 1, 0], [1, 1, 1]],
   [[0, 1, 0], [0, 1, 0]]],
  -- site 1: a < 2, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]]],
  -- site 2: a < 3, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]],
   [[0, 0, 2], [1, 0, 2], [0, 2, 2]]],
  -- site 3: a < 3, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]],
   [[0, 0, 2], [1, 0, 2], [0, 2, 2]]],
  -- site 4: a < 3, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]],
   [[0, 0, 2], [1, 0, 2], [0, 2, 2]]],
  -- site 5: a < 3, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]],
   [[0, 0, 2], [1, 0, 2], [0, 2, 2]]],
  -- site 6: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [0, 2], [2, 2]]],
  -- site 7: a < 3, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[0, 1], [1, 1]],
   [[1, 1], [1, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det8 : DetFn 8 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl8.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 42

/-- The part of the rank table with values [0] at the first 1 sites. -/
def rkTbl_0 : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[42, 42], [33, 41], [30, 42]], [[30, 29], [31, 40], [29, 41]], [[28, 27], [26, 41], [29, 42]]], [[[27, 26], [22, 25], [22, 25]], [[28, 27], [29, 39], [27, 40]], [[26, 25], [25, 38], [28, 41]]], [[[31, 30], [17, 29], [17, 29]], [[15, 14], [16, 28], [14, 41]], [[27, 26], [25, 40], [28, 42]]]], [[[[24, 23], [19, 22], [19, 22]], [[16, 15], [17, 20], [15, 21]], [[20, 19], [17, 20], [18, 21]]], [[[25, 24], [20, 23], [20, 23]], [[26, 25], [27, 38], [25, 39]], [[21, 20], [20, 37], [26, 40]]], [[[23, 22], [16, 21], [16, 21]], [[14, 13], [15, 20], [13, 38]], [[22, 21], [21, 39], [27, 41]]]], [[[[34, 33], [23, 32], [23, 32]], [[20, 19], [21, 30], [19, 31]], [[21, 20], [19, 30], [22, 31]]], [[[18, 17], [7, 16], [7, 16]], [[19, 18], [20, 29], [18, 30]], [[17, 16], [16, 28], [26, 41]]], [[[30, 29], [16, 28], [16, 28]], [[14, 13], [15, 27], [13, 40]], [[26, 25], [24, 39], [27, 42]]]]],
[[[[[21, 20], [16, 19], [16, 19]], [[13, 12], [14, 17], [12, 18]], [[14, 13], [13, 17], [15, 18]]], [[[10, 9], [5, 8], [5, 8]], [[11, 10], [12, 15], [10, 16]], [[9, 8], [8, 14], [14, 17]]], [[[17, 16], [12, 15], [12, 15]], [[10, 9], [11, 14], [9, 16]], [[13, 12], [12, 16], [14, 17]]]], [[[[22, 21], [17, 20], [17, 20]], [[14, 13], [15, 18], [13, 19]], [[15, 14], [14, 18], [16, 19]]], [[[23, 22], [18, 21], [18, 21]], [[24, 23], [25, 37], [23, 38]], [[16, 15], [15, 36], [24, 39]]], [[[18, 17], [13, 16], [13, 16]], [[11, 10], [12, 15], [10, 37]], [[17, 16], [16, 37], [25, 40]]]], [[[[20, 19], [15, 18], [15, 18]], [[12, 11], [13, 16], [11, 17]], [[13, 12], [12, 16], [14, 17]]], [[[10, 9], [5, 8], [5, 8]], [[11, 10], [12, 15], [10, 16]], [[9, 8], [8, 14], [23, 38]]], [[[19, 18], [14, 17], [14, 17]], [[12, 11], [13, 16], [11, 39]], [[18, 17], [17, 38], [26, 41]]]]],
[[[[[37, 36], [29, 35], [26, 35]], [[26, 25], [27, 33], [25, 34]], [[24, 23], [22, 33], [25, 34]]], [[[23, 22], [15, 21], [15, 21]], [[24, 23], [25, 31], [23, 32]], [[22, 21], [21, 30], [24, 33]]], [[[27, 26], [13, 25], [13, 25]], [[11, 10], [12, 24], [10, 32]], [[23, 22], [21, 32], [24, 33]]]], [[[[21, 20], [13, 19], [13, 19]], [[10, 9], [11, 17], [9, 18]], [[17, 16], [11, 17], [12, 18]]], [[[22, 21], [14, 20], [14, 20]], [[23, 22], [24, 30], [22, 31]], [[18, 17], [17, 29], [23, 32]]], [[[20, 19], [12, 18], [12, 18]], [[10, 9], [11, 17], [9, 30]], [[19, 18], [18, 37], [25, 41]]]], [[[[33, 32], [22, 31], [22, 31]], [[19, 18], [20, 29], [18, 30]], [[20, 19], [18, 29], [21, 30]]], [[[17, 16], [6, 15], [6, 15]], [[18, 17], [19, 28], [17, 29]], [[16, 15], [15, 27], [25, 40]]], [[[29, 28], [15, 27], [15, 27]], [[13, 12], [14, 26], [12, 39]], [[25, 24], [23, 38], [26, 42]]]]]],
[[[[[[36, 31], [32, 30], [17, 30]], [[29, 27], [30, 28], [16, 29]], [[18, 14], [16, 28], [16, 29]]], [[[26, 24], [21, 23], [13, 23]], [[27, 25], [28, 26], [14, 27]], [[17, 13], [15, 25], [15, 28]]], [[[24, 20], [10, 19], [10, 19]], [[8, 4], [9, 18], [7, 27]], [[17, 13], [15, 27], [15, 28]]]], [[[[23, 21], [18, 20], [10, 20]], [[15, 14], [16, 18], [9, 19]], [[14, 10], [12, 18], [9, 19]]], [[[24, 22], [19, 21], [11, 21]], [[25, 23], [26, 24], [12, 25]], [[15, 11], [13, 23], [13, 26]]], [[[22, 19], [9, 18], [9, 18]], [[7, 3], [8, 17], [6, 24]], [[16, 12], [14, 26], [14, 27]]]], [[[[30, 26], [19, 25], [13, 25]], [[16, 12], [17, 23], [12, 24]], [[14, 7], [12, 21], [12, 24]]], [[[14, 10], [3, 9], [3, 9]], [[15, 11], [16, 22], [11, 23]], [[13, 9], [12, 21], [13, 26]]], [[[23, 19], [9, 18], [9, 18]], [[7, 3], [8, 17], [6, 26]], [[16, 12], [14, 26], [14, 27]]]]],
[[[[[37, 32], [35, 31], [18, 31]], [[32, 28], [33, 29], [17, 30]], [[19, 15], [17, 29], [17, 30]]], [[[29, 25], [26, 24], [14, 24]], [[30, 26], [31, 27], [15, 28]], [[18, 14], [16, 26], [16, 29]]], [[[25, 21], [11, 20], [11, 20]], [[9, 5], [10, 19], [8, 28]], [[18, 14], [16, 28], [16, 29]]]], [[[[38, 33], [36, 32], [19, 32]], [[33, 29], [34, 30], [18, 31]], [[20, 16], [18, 30], [18, 31]]], [[[39, 34], [37, 33], [20, 33]], [[40, 35], [41, 36], [21, 37]], [[21, 17], [19, 31], [22, 38]]], [[[26, 22], [12, 21], [12, 21]], [[10, 6], [11, 20], [9, 33]], [[22, 18], [20, 32], [23, 39]]]], [[[[31, 27], [20, 26], [14, 26]], [[17, 13], [18, 24], [13, 25]], [[15, 8], [13, 22], [13, 25]]], [[[15, 11], [4, 10], [4, 10]], [[16, 12], [17, 23], [12, 24]], [[14, 10], [13, 22], [21, 35]]], [[[27, 23], [13, 22], [13, 22]], [[11, 7], [12, 21], [10, 34]], [[23, 19], [21, 33], [24, 40]]]]],
[[[[[35, 30], [28, 29], [16, 29]], [[25, 21], [26, 27], [15, 28]], [[17, 10], [15, 24], [15, 28]]], [[[22, 18], [14, 17], [12, 17]], [[23, 19], [24, 25], [13, 26]], [[16, 9], [14, 23], [14, 27]]], [[[23, 16], [9, 15], [9, 15]], [[7, 0], [8, 14], [6, 26]], [[16, 9], [14, 23], [14, 27]]]], [[[[20, 16], [12, 15], [10, 15]], [[9, 5], [10, 13], [8, 14]], [[14, 7], [10, 13], [9, 14]]], [[[21, 17], [13, 16], [11, 16]], [[22, 18], [23, 24], [12, 25]], [[15, 8], [13, 22], [13, 26]]], [[[19, 15], [11, 14], [9, 14]], [[9, 5], [10, 13], [8, 24]], [[18, 14], [17, 31], [22, 37]]]], [[[[32, 28], [21, 27], [15, 27]], [[18, 14], [19, 25], [14, 26]], [[16, 9], [14, 23], [14, 26]]], [[[16, 12], [5, 11], [5, 11]], [[17, 13], [18, 24], [13, 25]], [[15, 11], [14, 23], [24, 36]]], [[[28, 24], [14, 23], [14, 23]], [[12, 8], [13, 22], [11, 35]], [[24, 20], [22, 34], [25, 41]]]]]],
[[[[[[41, 40], [32, 39], [29, 39]], [[29, 28], [30, 37], [28, 38]], [[27, 26], [25, 37], [28, 38]]], [[[26, 25], [21, 24], [21, 24]], [[27, 26], [28, 35], [26, 36]], [[25, 24], [24, 34], [27, 37]]], [[[30, 29], [16, 28], [16, 28]], [[14, 13], [15, 27], [13, 36]], [[26, 25], [24, 36], [27, 37]]]], [[[[23, 22], [18, 21], [18, 21]], [[15, 14], [16, 19], [14, 20]], [[19, 18], [16, 19], [17, 20]]], [[[24, 23], [19, 22], [19, 22]], [[25, 24], [26, 33], [24, 34]], [[20, 19], [19, 32], [25, 35]]], [[[22, 21], [15, 20], [15, 20]], [[13, 12], [14, 19], [12, 33]], [[21, 20], [20, 35], [26, 36]]]], [[[[31, 30], [20, 29], [20, 29]], [[17, 16], [18, 27], [16, 28]], [[18, 17], [16, 27], [19, 28]]], [[[15, 14], [4, 13], [4, 13]], [[16, 15], [17, 26], [15, 27]], [[14, 13], [13, 25], [23, 35]]], [[[27, 26], [13, 25], [13, 25]], [[11, 10], [12, 24], [10, 35]], [[23, 22], [21, 35], [24, 36]]]]],
[[[[[21, 20], [16, 19], [16, 19]], [[13, 12], [14, 17], [12, 18]], [[14, 13], [13, 17], [15, 18]]], [[[20, 13], [15, 12], [11, 12]], [[23, 14], [24, 15], [13, 16]], [[13, 12], [12, 14], [14, 17]]], [[[17, 16], [11, 15], [11, 15]], [[9, 8], [10, 14], [8, 16]], [[13, 12], [12, 16], [14, 17]]]], [[[[22, 21], [17, 20], [17, 20]], [[14, 13], [15, 18], [13, 19]], [[15, 14], [14, 18], [16, 19]]], [[[23, 22], [18, 21], [18, 21]], [[24, 23], [25, 32], [21, 33]], [[16, 15], [15, 31], [22, 34]]], [[[18, 17], [12, 16], [12, 16]], [[10, 9], [11, 15], [9, 32]], [[17, 16], [16, 34], [23, 35]]]], [[[[20, 19], [15, 18], [15, 18]], [[12, 11], [13, 16], [11, 17]], [[13, 12], [12, 16], [14, 17]]], [[[10, 9], [4, 8], [4, 8]], [[11, 10], [12, 15], [10, 16]], [[9, 8], [8, 14], [21, 33]]], [[[19, 18], [13, 17], [13, 17]], [[11, 10], [12, 16], [10, 37]], [[18, 17], [17, 36], [24, 41]]]]],
[[[[[36, 35], [28, 34], [25, 34]], [[25, 24], [26, 32], [24, 33]], [[23, 22], [21, 32], [24, 33]]], [[[22, 21], [14, 20], [14, 20]], [[23, 22], [24, 30], [22, 31]], [[21, 20], [20, 29], [23, 32]]], [[[26, 25], [12, 24], [12, 24]], [[10, 9], [11, 23], [9, 31]], [[22, 21], [20, 31], [23, 32]]]], [[[[20, 19], [12, 18], [12, 18]], [[9, 8], [10, 16], [8, 17]], [[16, 15], [10, 16], [11, 17]]], [[[21, 20], [13, 19], [13, 19]], [[22, 21], [23, 29], [21, 30]], [[17, 16], [16, 28], [22, 31]]], [[[19, 18], [11, 17], [11, 17]], [[9, 8], [10, 16], [8, 29]], [[18, 17], [17, 36], [24, 40]]]], [[[[32, 31], [21, 30], [21, 30]], [[18, 17], [19, 28], [17, 29]], [[19, 18], [17, 28], [20, 29]]], [[[16, 15], [5, 14], [5, 14]], [[17, 16], [18, 27], [16, 28]], [[15, 14], [14, 26], [24, 39]]], [[[28, 27], [14, 26], [14, 26]], [[12, 11], [13, 25], [11, 38]], [[24, 23], [22, 37], [25, 42]]]]]]]

/-- The part of the rank table with values [1] at the first 1 sites. -/
def rkTbl_1 : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[42, 36], [34, 35], [31, 35]], [[31, 28], [32, 33], [30, 34]], [[29, 14], [27, 28], [30, 34]]], [[[28, 25], [23, 24], [23, 24]], [[29, 26], [30, 31], [28, 32]], [[27, 13], [26, 27], [29, 33]]], [[[32, 20], [18, 19], [18, 19]], [[16, 4], [17, 18], [15, 31]], [[28, 13], [26, 27], [29, 33]]]], [[[[25, 22], [20, 21], [20, 21]], [[17, 14], [18, 19], [16, 20]], [[21, 10], [18, 19], [19, 20]]], [[[26, 23], [21, 22], [21, 22]], [[27, 24], [28, 29], [26, 30]], [[22, 11], [21, 25], [27, 31]]], [[[24, 19], [17, 18], [17, 18]], [[15, 3], [16, 17], [14, 29]], [[23, 12], [22, 26], [28, 32]]]], [[[[35, 26], [24, 25], [24, 25]], [[21, 12], [22, 23], [20, 24]], [[22, 7], [20, 21], [23, 24]]], [[[19, 10], [8, 9], [8, 9]], [[20, 11], [21, 22], [19, 23]], [[18, 9], [17, 21], [27, 31]]], [[[31, 19], [17, 18], [17, 18]], [[15, 3], [16, 17], [14, 30]], [[27, 12], [25, 26], [28, 32]]]]],
[[[[[22, 19], [17, 18], [17, 18]], [[14, 11], [15, 16], [13, 17]], [[15, 7], [14, 16], [16, 17]]], [[[11, 8], [6, 7], [6, 7]], [[12, 9], [13, 14], [11, 15]], [[10, 6], [9, 13], [15, 16]]], [[[18, 15], [13, 14], [13, 14]], [[11, 0], [12, 13], [10, 15]], [[14, 6], [13, 15], [15, 16]]]], [[[[23, 20], [18, 19], [18, 19]], [[15, 12], [16, 17], [14, 18]], [[16, 8], [15, 17], [17, 18]]], [[[24, 21], [19, 20], [19, 20]], [[25, 22], [26, 27], [24, 28]], [[17, 9], [16, 23], [25, 29]]], [[[19, 16], [14, 15], [14, 15]], [[12, 1], [13, 14], [11, 27]], [[18, 10], [17, 24], [26, 30]]]], [[[[21, 18], [16, 17], [16, 17]], [[13, 10], [14, 15], [12, 16]], [[14, 6], [13, 15], [15, 16]]], [[[11, 8], [6, 7], [6, 7]], [[12, 9], [13, 14], [11, 15]], [[10, 7], [9, 13], [24, 28]]], [[[20, 17], [15, 16], [15, 16]], [[13, 2], [14, 15], [12, 29]], [[19, 11], [18, 25], [27, 31]]]]],
[[[[[38, 32], [30, 31], [27, 31]], [[27, 21], [28, 29], [26, 30]], [[25, 10], [23, 24], [26, 30]]], [[[24, 18], [16, 17], [16, 17]], [[25, 19], [26, 27], [24, 28]], [[23, 9], [22, 23], [25, 29]]], [[[28, 16], [14, 15], [14, 15]], [[12, 0], [13, 14], [11, 27]], [[24, 9], [22, 23], [25, 29]]]], [[[[22, 16], [14, 15], [14, 15]], [[11, 5], [12, 13], [10, 14]], [[18, 7], [12, 13], [13, 14]]], [[[23, 17], [15, 16], [15, 16]], [[24, 18], [25, 26], [23, 27]], [[19, 8], [18, 22], [24, 28]]], [[[21, 15], [13, 14], [13, 14]], [[11, 1], [12, 13], [10, 26]], [[20, 10], [19, 24], [26, 30]]]], [[[[34, 25], [23, 24], [23, 24]], [[20, 11], [21, 22], [19, 23]], [[21, 6], [19, 20], [22, 23]]], [[[18, 9], [7, 8], [7, 8]], [[19, 10], [20, 21], [18, 22]], [[17, 8], [16, 20], [26, 30]]], [[[30, 18], [16, 17], [16, 17]], [[14, 2], [15, 16], [13, 29]], [[26, 11], [24, 25], [27, 31]]]]]],
[[[[[[42, 37], [35, 36], [32, 36]], [[32, 31], [33, 34], [31, 35]], [[30, 15], [28, 29], [31, 35]]], [[[29, 28], [26, 27], [26, 27]], [[30, 29], [31, 32], [29, 33]], [[28, 14], [27, 28], [30, 34]]], [[[33, 21], [19, 20], [19, 20]], [[17, 5], [18, 19], [16, 32]], [[29, 14], [27, 28], [30, 34]]]], [[[[26, 25], [23, 24], [23, 24]], [[20, 19], [21, 22], [19, 23]], [[22, 11], [21, 22], [22, 23]]], [[[27, 26], [24, 25], [24, 25]], [[28, 27], [29, 30], [27, 31]], [[23, 12], [22, 26], [28, 32]]], [[[25, 20], [18, 19], [18, 19]], [[16, 4], [17, 18], [15, 30]], [[24, 13], [23, 27], [29, 33]]]], [[[[36, 27], [25, 26], [25, 26]], [[22, 13], [23, 24], [21, 25]], [[23, 8], [21, 22], [24, 25]]], [[[20, 11], [9, 10], [9, 10]], [[21, 12], [22, 23], [20, 24]], [[19, 10], [18, 22], [28, 32]]], [[[32, 20], [18, 19], [18, 19]], [[16, 4], [17, 18], [15, 31]], [[28, 13], [26, 27], [29, 33]]]]],
[[[[[42, 38], [36, 37], [33, 37]], [[33, 32], [34, 35], [32, 36]], [[31, 16], [29, 30], [32, 36]]], [[[30, 29], [27, 28], [27, 28]], [[31, 30], [32, 33], [30, 34]], [[29, 15], [28, 29], [31, 35]]], [[[34, 22], [20, 21], [20, 21]], [[18, 6], [19, 20], [17, 33]], [[30, 15], [28, 29], [31, 35]]]], [[[[42, 39], [37, 38], [34, 38]], [[34, 33], [35, 36], [33, 37]], [[32, 17], [30, 31], [33, 37]]], [[[42, 40], [38, 39], [35, 39]], [[42, 41], [42, 42], [36, 42]], [[33, 18], [31, 32], [37, 42]]], [[[35, 23], [21, 22], [21, 22]], [[19, 7], [20, 21], [18, 34]], [[34, 19], [32, 33], [38, 42]]]], [[[[37, 28], [26, 27], [26, 27]], [[23, 14], [24, 25], [22, 26]], [[24, 9], [22, 23], [25, 26]]], [[[21, 12], [10, 11], [10, 11]], [[22, 13], [23, 24], [21, 25]], [[20, 11], [19, 23], [35, 36]]], [[[36, 24], [22, 23], [22, 23]], [[20, 8], [21, 22], [19, 35]], [[35, 20], [33, 34], [39, 42]]]]],
[[[[[39, 33], [31, 32], [28, 32]], [[28, 22], [29, 30], [27, 31]], [[26, 11], [24, 25], [27, 31]]], [[[25, 19], [17, 18], [17, 18]], [[26, 20], [27, 28], [25, 29]], [[24, 10], [23, 24], [26, 30]]], [[[29, 17], [15, 16], [15, 16]], [[13, 1], [14, 15], [12, 28]], [[25, 10], [23, 24], [26, 30]]]], [[[[23, 17], [15, 16], [15, 16]], [[12, 6], [13, 14], [11, 15]], [[19, 8], [13, 14], [14, 15]]], [[[24, 18], [16, 17], [16, 17]], [[25, 19], [26, 27], [24, 28]], [[20, 9], [19, 23], [25, 29]]], [[[22, 16], [14, 15], [14, 15]], [[12, 6], [13, 14], [11, 27]], [[21, 15], [20, 32], [37, 38]]]], [[[[38, 29], [27, 28], [27, 28]], [[24, 15], [25, 26], [23, 27]], [[25, 10], [23, 24], [26, 27]]], [[[22, 13], [11, 12], [11, 12]], [[23, 14], [24, 25], [22, 26]], [[21, 12], [20, 24], [36, 37]]], [[[37, 25], [23, 24], [23, 24]], [[21, 9], [22, 23], [20, 36]], [[36, 21], [34, 35], [40, 42]]]]]],
[[[[[[41, 35], [33, 34], [30, 34]], [[30, 27], [31, 32], [29, 33]], [[28, 13], [26, 27], [29, 33]]], [[[27, 24], [22, 23], [22, 23]], [[28, 25], [29, 30], [27, 31]], [[26, 12], [25, 26], [28, 32]]], [[[31, 19], [17, 18], [17, 18]], [[15, 3], [16, 17], [14, 30]], [[27, 12], [25, 26], [28, 32]]]], [[[[24, 21], [19, 20], [19, 20]], [[16, 13], [17, 18], [15, 19]], [[20, 9], [17, 18], [18, 19]]], [[[25, 22], [20, 21], [20, 21]], [[26, 23], [27, 28], [25, 29]], [[21, 10], [20, 24], [26, 30]]], [[[23, 18], [16, 17], [16, 17]], [[14, 2], [15, 16], [13, 28]], [[22, 11], [21, 25], [27, 31]]]], [[[[34, 25], [23, 24], [23, 24]], [[20, 11], [21, 22], [19, 23]], [[21, 6], [19, 20], [22, 23]]], [[[18, 9], [7, 8], [7, 8]], [[19, 10], [20, 21], [18, 22]], [[17, 8], [16, 20], [26, 30]]], [[[30, 18], [16, 17], [16, 17]], [[14, 2], [15, 16], [13, 29]], [[26, 11], [24, 25], [27, 31]]]]],
[[[[[22, 19], [17, 18], [17, 18]], [[14, 11], [15, 16], [13, 17]], [[15, 7], [14, 16], [16, 17]]], [[[11, 10], [8, 9], [8, 9]], [[12, 11], [13, 14], [11, 15]], [[10, 6], [9, 13], [15, 16]]], [[[18, 15], [13, 14], [13, 14]], [[11, 0], [12, 13], [10, 15]], [[14, 6], [13, 15], [15, 16]]]], [[[[23, 20], [18, 19], [18, 19]], [[15, 12], [16, 17], [14, 18]], [[16, 8], [15, 17], [17, 18]]], [[[24, 21], [19, 20], [19, 20]], [[25, 22], [26, 27], [24, 28]], [[17, 9], [16, 23], [25, 29]]], [[[19, 16], [14, 15], [14, 15]], [[12, 1], [13, 14], [11, 27]], [[18, 10], [17, 24], [26, 30]]]], [[[[21, 18], [16, 17], [16, 17]], [[13, 10], [14, 15], [12, 16]], [[14, 6], [13, 15], [15, 16]]], [[[11, 8], [6, 7], [6, 7]], [[12, 9], [13, 14], [11, 15]], [[10, 7], [9, 13], [24, 28]]], [[[20, 17], [15, 16], [15, 16]], [[13, 7], [14, 15], [12, 34]], [[19, 16], [18, 33], [38, 40]]]]],
[[[[[40, 34], [32, 33], [29, 33]], [[29, 23], [30, 31], [28, 32]], [[27, 12], [25, 26], [28, 32]]], [[[26, 20], [18, 19], [18, 19]], [[27, 21], [28, 29], [26, 30]], [[25, 11], [24, 25], [27, 31]]], [[[30, 18], [16, 17], [16, 17]], [[14, 2], [15, 16], [13, 29]], [[26, 11], [24, 25], [27, 31]]]], [[[[24, 18], [16, 17], [16, 17]], [[13, 7], [14, 15], [12, 16]], [[20, 9], [14, 15], [15, 16]]], [[[25, 19], [17, 18], [17, 18]], [[26, 20], [27, 28], [25, 29]], [[21, 10], [20, 24], [26, 30]]], [[[23, 17], [15, 16], [15, 16]], [[13, 7], [14, 15], [12, 28]], [[22, 16], [21, 35], [38, 39]]]], [[[[39, 30], [28, 29], [28, 29]], [[25, 16], [26, 27], [24, 28]], [[26, 11], [24, 25], [27, 28]]], [[[23, 14], [12, 13], [12, 13]], [[24, 15], [25, 26], [23, 27]], [[22, 13], [21, 25], [37, 38]]], [[[38, 26], [24, 25], [24, 25]], [[22, 10], [23, 24], [21, 37]], [[37, 22], [35, 36], [41, 42]]]]]]]

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `41` minus the length of the longest path that starts there
    and stays off the cycle; `41` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List (List (List (List Nat))))))) :=
  [rkTbl_0, rkTbl_1]

/-- Rank of a configuration. -/
def rk8 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    (((((((rkTbl.getD a0 []).getD a1 []).getD a2 []).getD a3 []).getD a4 []).getD a5 []).getD a6 []).getD a7 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc8.WellFormed = true := by small_check

theorem good_ok :
    gc8.configs.all (fun c =>
      (List.range 8).all (fun i => decide (c.getD i 0 < ms8.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc8.configs.length).all (fun t =>
      decide (det8 (gc8.movers.getD t 0)
          (GoodCycle.tripleAt gc8.n (gc8.configs.getD t []) (gc8.movers.getD t 0)) =
        (gc8.configs.getD ((t + 1) % gc8.configs.length) []).getD
          (gc8.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc8.configs.all (fun c =>
      decide ((privilegedSites gc8.n det8 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc8.configs.length).all (fun t =>
      decide (applyDet gc8.n det8 (gc8.configs.getD t []) (gc8.movers.getD t 0) ∈
        gc8.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc8.n).all (fun i => decide (i ∈ gc8.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 8).all (fun j => decide (ms8.getD j 0 ≤ 3)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 8).all (fun i => (List.range 3).all (fun a =>
      (List.range (ms8.getD i 0)).all (fun x => (List.range 3).all (fun b =>
        decide (det8 i [a, x, b] < ms8.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 8 det8 c ≠ [] ∧
    ((rk8 c = rkBig ∧ c ∈ cyc8) ∨
      (privilegedSites 8 det8 c).all
        (fun i => decide (rk8 c < rk8 (applyDet 8 det8 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 8 det8 c ≠ [] ∧
    ((rk8 c = rkBig ∧ c ∈ cyc8) ∨
      (privilegedSites 8 det8 c).all
        (fun i => decide (rk8 c < rk8 (applyDet 8 det8 c i))) = true) := by
  unfold stepChk at h
  exact of_decide_eq_true h

theorem split2 (rest : List Nat) (p : List Nat → Bool)
    (h0 : (enumerateConfigs rest).all (fun t => p (0 :: t)) = true)
    (h1 : (enumerateConfigs rest).all (fun t => p (1 :: t)) = true) :
    (enumerateConfigs (2 :: rest)).all p = true := by
  apply enumerateConfigs_all_cons
  intro v hv
  have hcases : v = 0 ∨ v = 1 := by omega
  rcases hcases with rfl | rfl
  · exact h0
  · exact h1

theorem split3 (rest : List Nat) (p : List Nat → Bool)
    (h0 : (enumerateConfigs rest).all (fun t => p (0 :: t)) = true)
    (h1 : (enumerateConfigs rest).all (fun t => p (1 :: t)) = true)
    (h2 : (enumerateConfigs rest).all (fun t => p (2 :: t)) = true) :
    (enumerateConfigs (3 :: rest)).all p = true := by
  apply enumerateConfigs_all_cons
  intro v hv
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem pass_0_0_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_0_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_0_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_0_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_0_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_0_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_0_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_0_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_0_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_0_1_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_1_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_1_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_1_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_1_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_1_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_1_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_1_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_1_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_0_2_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_2_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_2_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_2_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_2_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_2_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_2_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_2_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_2_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_0_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_0_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_0_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_0_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_0_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_0_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_0_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_0_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_0_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_1_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_1_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_1_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_1_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_1_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_1_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_1_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_1_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_1_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_2_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_2_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_2_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_2_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_2_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_2_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_2_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_2_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_2_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 2 :: 2 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms8).all stepChk = true :=
  (split2 [3, 3, 3, 3, 3, 3, 2] stepChk
    (split3 [3, 3, 3, 3, 3, 2] (fun t => stepChk (0 :: t))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (0 :: 0 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 0 :: 0 :: t))
          pass_0_0_0_0
          pass_0_0_0_1
          pass_0_0_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 0 :: 1 :: t))
          pass_0_0_1_0
          pass_0_0_1_1
          pass_0_0_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 0 :: 2 :: t))
          pass_0_0_2_0
          pass_0_0_2_1
          pass_0_0_2_2))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (0 :: 1 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 1 :: 0 :: t))
          pass_0_1_0_0
          pass_0_1_0_1
          pass_0_1_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 1 :: 1 :: t))
          pass_0_1_1_0
          pass_0_1_1_1
          pass_0_1_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 1 :: 2 :: t))
          pass_0_1_2_0
          pass_0_1_2_1
          pass_0_1_2_2))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (0 :: 2 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 2 :: 0 :: t))
          pass_0_2_0_0
          pass_0_2_0_1
          pass_0_2_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 2 :: 1 :: t))
          pass_0_2_1_0
          pass_0_2_1_1
          pass_0_2_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 2 :: 2 :: t))
          pass_0_2_2_0
          pass_0_2_2_1
          pass_0_2_2_2)))
    (split3 [3, 3, 3, 3, 3, 2] (fun t => stepChk (1 :: t))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (1 :: 0 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 0 :: 0 :: t))
          pass_1_0_0_0
          pass_1_0_0_1
          pass_1_0_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 0 :: 1 :: t))
          pass_1_0_1_0
          pass_1_0_1_1
          pass_1_0_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 0 :: 2 :: t))
          pass_1_0_2_0
          pass_1_0_2_1
          pass_1_0_2_2))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (1 :: 1 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 1 :: 0 :: t))
          pass_1_1_0_0
          pass_1_1_0_1
          pass_1_1_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 1 :: 1 :: t))
          pass_1_1_1_0
          pass_1_1_1_1
          pass_1_1_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 1 :: 2 :: t))
          pass_1_1_2_0
          pass_1_1_2_1
          pass_1_1_2_2))
      (split3 [3, 3, 3, 3, 2] (fun t => stepChk (1 :: 2 :: t))
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 2 :: 0 :: t))
          pass_1_2_0_0
          pass_1_2_0_1
          pass_1_2_0_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 2 :: 1 :: t))
          pass_1_2_1_0
          pass_1_2_1_1
          pass_1_2_1_2)
        (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 2 :: 2 :: t))
          pass_1_2_2_0
          pass_1_2_2_1
          pass_1_2_2_2))))

/-! ## From the checks to the predicates -/

theorem ms8_length : ms8.length = 8 := rfl

theorem ms8_prod : listProd ms8 = 2916 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 8 ms8 c) :
    c ∈ enumerateConfigs ms8 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms8_length]
  exact hc

theorem good8 : goodCycleForMs gc8 ms8 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt8 : DetExtendsCycle gc8 det8 := by
  intro t ht
  show det8 (gc8.movers.getD t 0)
      (GoodCycle.tripleAt gc8.n (gc8.configs.getD t []) (gc8.movers.getD t 0)) =
    (gc8.configs.getD ((t + 1) % gc8.configs.length) []).getD (gc8.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness8 : Liveness gc8.n ms8 det8 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood8 : MEAtGood gc8 det8 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure8 : Closure gc8 det8 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness8 : Fairness gc8 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc8 ms8 det8 y x) :
    rk8 y < rk8 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk8 x < k → Acc (BadStep gc8 ms8 det8) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk8 y < rk8 x := rank_step hyx
    omega

theorem convergence8 : Convergence gc8 ms8 det8 := by
  show WellFounded (BadStep gc8 ms8 det8)
  exact WellFounded.intro (fun x => acc_of_rank (rk8 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange8 : RuleInRange gc8.n ms8 det8 := by
  intro c hc i hi
  have hb : ∀ j, j < 8 → c.getD j 0 < ms8.getD j 0 := hc.2
  have hi' : i < 8 := hi
  have h1 : (i + 8 - 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 8 → ms8.getD j 0 ≤ 3 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 8 - 1) % 8) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms8.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 8) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 8 c i =
      [c.getD ((i + 8 - 1) % 8) 0, c.getD i 0, c.getD ((i + 1) % 8) 0] := rfl
  show det8 i (GoodCycle.tripleAt 8 c i) < ms8.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n8_valid : IsValidSelfStabilizingSystem gc8 ms8 det8 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good8, detExt8, liveness8, meAtGood8, closure8,
    fairness8, convergence8, ruleInRange8⟩

theorem hasValidSystem_ms8 : HasValidSystem ms8 := by
  unfold HasValidSystem
  exact ⟨gc8, det8, n8_valid⟩

/-- `M_8 ≤ 2916`: some valid system on 8 sites has product 2916. -/
theorem M8_le_2916 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2916 :=
  ⟨ms8, ms8_length, hasValidSystem_ms8, ms8_prod⟩

#print axioms n8_valid
#print axioms M8_le_2916

end StripCup2_8
end TokenRing
