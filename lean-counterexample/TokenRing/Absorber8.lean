/-
  TokenRing.Absorber8

  A valid self-stabilizing system on `n = 8` sites.

  Alphabet sizes `ms8 = [2, 2, 3, 4, 3, 3, 2, 3]`, product 2592.
  Good cycle of length 55.

  Main statements:
    * `n8_valid : IsValidSelfStabilizingSystem gc8 ms8 det8`
    * `M8_le_2592 :
        ∃ ms, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2592`

  GENERATED FILE.  Data source: `witnesses/witness_n8_p2592.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace Absorber8, tag 8, small kernel, big kernel, prefix 4).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det8` is a total `DetFn 8` given by lookup in `tbl8`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      55 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 2592 valid
      configurations (`enumerateConfigs ms8`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk8`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk8 y < rk8 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 4 sites into 48 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace Absorber8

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

/-- Alphabet sizes; the product is 2592. -/
def ms8 : List Nat := [2, 2, 3, 4, 3, 3, 2, 3]

/-- The 55 configurations of the good cycle, in cycle order. -/
def cyc8 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 2, 0, 0, 0, 0, 0],
  [1, 0, 2, 1, 0, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0],
  [1, 0, 1, 2, 0, 0, 0, 0],
  [1, 0, 0, 2, 0, 0, 0, 0],
  [1, 1, 0, 2, 0, 0, 0, 0],
  [1, 1, 2, 2, 0, 0, 0, 0],
  [1, 1, 2, 0, 0, 0, 0, 0],
  [1, 1, 2, 1, 0, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, 3, 0, 0, 0, 0],
  [1, 1, 0, 3, 1, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 0],
  [1, 1, 1, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 0, 0],
  [1, 0, 2, 0, 1, 0, 0, 0],
  [1, 0, 2, 2, 1, 0, 0, 0],
  [1, 0, 2, 2, 2, 0, 0, 0],
  [1, 0, 2, 2, 2, 1, 0, 0],
  [1, 0, 2, 2, 0, 1, 0, 0],
  [1, 0, 2, 0, 0, 1, 0, 0],
  [1, 0, 2, 1, 0, 1, 0, 0],
  [1, 0, 1, 1, 0, 1, 0, 0],
  [1, 0, 1, 2, 0, 1, 0, 0],
  [1, 0, 0, 2, 0, 1, 0, 0],
  [1, 1, 0, 2, 0, 1, 0, 0],
  [1, 1, 2, 2, 0, 1, 0, 0],
  [1, 1, 2, 0, 0, 1, 0, 0],
  [1, 1, 2, 1, 0, 1, 0, 0],
  [1, 1, 0, 1, 0, 1, 0, 0],
  [1, 1, 0, 3, 0, 1, 0, 0],
  [1, 1, 0, 3, 2, 1, 0, 0],
  [1, 1, 0, 1, 2, 1, 0, 0],
  [1, 1, 0, 1, 1, 1, 0, 0],
  [1, 1, 0, 1, 1, 2, 0, 0],
  [1, 1, 0, 1, 1, 2, 1, 0],
  [1, 1, 0, 1, 1, 2, 1, 1],
  [1, 1, 0, 1, 1, 2, 0, 1],
  [1, 1, 0, 1, 1, 2, 0, 2],
  [0, 1, 0, 1, 1, 2, 0, 2],
  [0, 0, 0, 1, 1, 2, 0, 2],
  [0, 0, 1, 1, 1, 2, 0, 2],
  [0, 0, 1, 3, 1, 2, 0, 2],
  [0, 0, 0, 3, 1, 2, 0, 2],
  [0, 0, 0, 0, 1, 2, 0, 2],
  [0, 0, 0, 0, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 1, 2],
  [0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 1]
]

/-- `mov8[t]` is the site that moves between `cyc8[t]` and `cyc8[t + 1]`. -/
def mov8 : List Nat :=
  [0, 1, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 3, 2, 3, 4, 3, 2, 1, 2, 3, 4, 5, 4, 3, 3, 2, 3, 2, 1, 2, 3, 3, 2, 3, 4, 3, 4, 5, 6, 7, 6, 7, 0, 1, 2, 3, 2, 3, 4, 5, 6, 7, 6, 7]

/-- The good cycle. -/
def gc8 : GoodCycle := { configs := cyc8, movers := mov8, n := 8 }

/-- Rule table: `tbl8[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 8).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl8 : List (List (List (List Nat))) := [
  -- site 0: a < 3, x < 2, b < 2
  [[[1, 0], [1, 1]],
   [[0, 0], [1, 1]],
   [[0, 0], [0, 0]]],
  -- site 1: a < 2, x < 2, b < 3
  [[[0, 0, 0], [0, 0, 0]],
   [[1, 0, 0], [1, 0, 1]]],
  -- site 2: a < 2, x < 3, b < 4
  [[[0, 1, 0, 0], [2, 1, 0, 0], [2, 1, 2, 1]],
   [[1, 0, 2, 0], [1, 0, 2, 0], [2, 0, 2, 0]]],
  -- site 3: a < 3, x < 4, b < 3
  [[[0, 0, 3], [3, 1, 1], [2, 0, 0], [3, 0, 1]],
   [[0, 0, 0], [2, 3, 0], [2, 0, 0], [0, 3, 0]],
   [[1, 2, 0], [1, 0, 0], [0, 2, 2], [0, 0, 1]]],
  -- site 4: a < 4, x < 3, b < 3
  [[[0, 0, 0], [1, 0, 0], [0, 0, 0]],
   [[0, 0, 0], [0, 1, 1], [0, 1, 1]],
   [[0, 0, 0], [2, 0, 0], [2, 0, 0]],
   [[1, 2, 0], [1, 1, 1], [0, 2, 0]]],
  -- site 5: a < 3, x < 3, b < 2
  [[[0, 0], [1, 0], [0, 0]],
   [[0, 0], [2, 0], [2, 2]],
   [[1, 0], [1, 1], [0, 0]]],
  -- site 6: a < 3, x < 2, b < 3
  [[[0, 0, 1], [0, 0, 1]],
   [[0, 0, 1], [0, 1, 1]],
   [[1, 0, 0], [1, 0, 0]]],
  -- site 7: a < 2, x < 3, b < 2
  [[[0, 0], [0, 2], [2, 2]],
   [[0, 1], [1, 1], [1, 2]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det8 : DetFn 8 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl8.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 105

/-- The part of the rank table with values [0] at the first 1 sites. -/
def rkTbl_0 : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[105, 105, 105], [41, 105, 105]], [[100, 99, 102], [35, 104, 103]], [[39, 38, 105], [40, 37, 36]]], [[[103, 102, 99], [56, 101, 100]], [[35, 34, 98], [32, 100, 99]], [[36, 35, 105], [37, 34, 33]]], [[[27, 26, 23], [16, 25, 24]], [[28, 27, 89], [25, 91, 90]], [[14, 13, 22], [15, 12, 11]]]],
[[[[100, 99, 96], [46, 98, 97]], [[27, 26, 88], [24, 90, 89]], [[44, 43, 95], [45, 42, 41]]], [[[99, 98, 95], [45, 97, 96]], [[31, 30, 94], [28, 96, 95]], [[32, 31, 105], [33, 30, 29]]], [[[29, 28, 25], [18, 27, 26]], [[30, 29, 91], [27, 93, 92]], [[16, 15, 24], [17, 14, 13]]]],
[[[[104, 103, 100], [49, 102, 101]], [[104, 103, 99], [43, 101, 100]], [[47, 46, 99], [48, 45, 44]]], [[[25, 24, 21], [9, 23, 22]], [[34, 33, 20], [8, 22, 21]], [[35, 34, 98], [36, 33, 32]]], [[[26, 25, 22], [10, 24, 23]], [[27, 26, 88], [24, 90, 89]], [[8, 7, 21], [9, 6, 5]]]],
[[[[101, 100, 97], [54, 99, 98]], [[28, 27, 89], [25, 91, 90]], [[52, 51, 96], [53, 50, 49]]], [[[102, 101, 98], [55, 100, 99]], [[34, 33, 97], [31, 99, 98]], [[35, 34, 105], [36, 33, 32]]], [[[28, 27, 24], [17, 26, 25]], [[29, 28, 90], [26, 92, 91]], [[15, 14, 23], [16, 13, 12]]]]],
[[[[[99, 98, 95], [44, 97, 96]], [[99, 98, 94], [38, 96, 95]], [[42, 41, 94], [43, 40, 39]]], [[[94, 93, 89], [59, 92, 91]], [[38, 37, 89], [35, 91, 90]], [[39, 38, 91], [40, 37, 36]]], [[[97, 96, 92], [43, 95, 94]], [[98, 97, 93], [37, 95, 94]], [[41, 40, 91], [42, 39, 38]]]],
[[[[102, 101, 98], [47, 100, 99]], [[102, 101, 97], [41, 99, 98]], [[45, 44, 97], [46, 43, 42]]], [[[100, 99, 96], [46, 98, 97]], [[32, 31, 95], [29, 97, 96]], [[33, 32, 105], [34, 31, 30]]], [[[30, 29, 26], [21, 28, 27]], [[31, 30, 92], [28, 94, 93]], [[19, 18, 25], [20, 17, 16]]]],
[[[[103, 102, 99], [48, 101, 100]], [[103, 102, 98], [42, 100, 99]], [[46, 45, 98], [47, 44, 43]]], [[[24, 23, 20], [8, 22, 21]], [[33, 32, 19], [7, 21, 20]], [[34, 33, 90], [35, 32, 31]]], [[[25, 24, 21], [9, 23, 22]], [[26, 25, 87], [23, 89, 88]], [[7, 6, 20], [8, 5, 4]]]],
[[[[98, 97, 94], [43, 96, 95]], [[27, 26, 88], [24, 90, 89]], [[41, 40, 93], [42, 39, 38]]], [[[101, 100, 97], [54, 99, 98]], [[33, 32, 96], [30, 98, 97]], [[34, 33, 105], [35, 32, 31]]], [[[27, 26, 23], [16, 25, 24]], [[28, 27, 89], [25, 91, 90]], [[14, 13, 22], [15, 12, 11]]]]],
[[[[[100, 99, 96], [45, 98, 97]], [[100, 99, 95], [39, 97, 96]], [[43, 42, 95], [44, 41, 40]]], [[[95, 94, 90], [60, 93, 92]], [[39, 38, 90], [36, 92, 91]], [[40, 39, 92], [41, 38, 37]]], [[[98, 97, 93], [44, 96, 95]], [[99, 98, 94], [38, 96, 95]], [[42, 41, 92], [43, 40, 39]]]],
[[[[101, 100, 97], [46, 99, 98]], [[101, 100, 96], [40, 98, 97]], [[44, 43, 96], [45, 42, 41]]], [[[94, 93, 89], [45, 92, 91]], [[31, 30, 89], [28, 91, 90]], [[32, 31, 91], [33, 30, 29]]], [[[29, 28, 25], [20, 27, 26]], [[30, 29, 88], [27, 90, 89]], [[18, 17, 24], [19, 16, 15]]]],
[[[[99, 98, 95], [44, 97, 96]], [[99, 98, 94], [38, 96, 95]], [[42, 41, 94], [43, 40, 39]]], [[[96, 95, 91], [61, 94, 93]], [[40, 39, 91], [37, 93, 92]], [[41, 40, 93], [42, 39, 38]]], [[[97, 96, 92], [62, 95, 94]], [[98, 97, 93], [37, 95, 94]], [[41, 40, 91], [42, 39, 38]]]],
[[[[93, 92, 88], [42, 91, 90]], [[26, 25, 86], [23, 88, 87]], [[40, 39, 87], [41, 38, 37]]], [[[94, 93, 89], [53, 92, 91]], [[32, 31, 89], [29, 91, 90]], [[33, 32, 91], [34, 31, 30]]], [[[26, 25, 22], [15, 24, 23]], [[27, 26, 87], [24, 89, 88]], [[13, 12, 21], [14, 11, 10]]]]]],
[[[[[[97, 96, 93], [40, 95, 94]], [[97, 96, 92], [34, 94, 93]], [[38, 37, 92], [39, 36, 35]]], [[[92, 91, 87], [55, 90, 89]], [[34, 33, 87], [31, 89, 88]], [[35, 34, 89], [36, 33, 32]]], [[[26, 25, 22], [15, 24, 23]], [[27, 26, 80], [24, 82, 81]], [[13, 12, 21], [14, 11, 10]]]],
[[[[89, 88, 84], [45, 87, 86]], [[26, 25, 79], [23, 81, 80]], [[43, 42, 83], [44, 41, 40]]], [[[88, 87, 83], [44, 86, 85]], [[30, 29, 83], [27, 85, 84]], [[31, 30, 105], [32, 29, 28]]], [[[28, 27, 24], [17, 26, 25]], [[29, 28, 82], [26, 84, 83]], [[15, 14, 23], [16, 13, 12]]]],
[[[[85, 84, 80], [41, 83, 82]], [[22, 21, 75], [19, 77, 76]], [[39, 38, 79], [40, 37, 36]]], [[[19, 18, 15], [8, 17, 16]], [[21, 20, 14], [7, 16, 15]], [[34, 33, 78], [35, 32, 31]]], [[[20, 19, 16], [9, 18, 17]], [[21, 20, 74], [18, 76, 75]], [[7, 6, 15], [8, 5, 4]]]],
[[[[90, 89, 85], [53, 88, 87]], [[27, 26, 80], [24, 82, 81]], [[51, 50, 84], [52, 49, 48]]], [[[91, 90, 86], [54, 89, 88]], [[33, 32, 86], [30, 88, 87]], [[34, 33, 88], [35, 32, 31]]], [[[27, 26, 23], [16, 25, 24]], [[28, 27, 81], [25, 83, 82]], [[14, 13, 22], [15, 12, 11]]]]],
[[[[[98, 97, 94], [43, 96, 95]], [[98, 97, 93], [37, 95, 94]], [[41, 40, 93], [42, 39, 38]]], [[[93, 92, 88], [58, 91, 90]], [[37, 36, 88], [34, 90, 89]], [[38, 37, 90], [39, 36, 35]]], [[[96, 95, 91], [42, 94, 93]], [[97, 96, 92], [36, 94, 93]], [[40, 39, 90], [41, 38, 37]]]],
[[[[84, 83, 79], [40, 82, 81]], [[21, 20, 74], [18, 76, 75]], [[38, 37, 78], [39, 36, 35]]], [[[83, 82, 78], [39, 81, 80]], [[29, 28, 78], [26, 80, 79]], [[30, 29, 86], [31, 28, 27]]], [[[27, 26, 23], [16, 25, 24]], [[28, 27, 77], [25, 79, 78]], [[14, 13, 22], [15, 12, 11]]]],
[[[[85, 84, 80], [41, 83, 82]], [[22, 21, 75], [19, 77, 76]], [[39, 38, 79], [40, 37, 36]]], [[[19, 18, 15], [7, 17, 16]], [[21, 20, 14], [6, 16, 15]], [[33, 32, 78], [34, 31, 30]]], [[[20, 19, 16], [8, 18, 17]], [[21, 20, 74], [18, 76, 75]], [[6, 5, 15], [7, 4, 3]]]],
[[[[89, 88, 84], [42, 87, 86]], [[26, 25, 79], [23, 81, 80]], [[40, 39, 83], [41, 38, 37]]], [[[90, 89, 85], [53, 88, 87]], [[32, 31, 85], [29, 87, 86]], [[33, 32, 87], [34, 31, 30]]], [[[26, 25, 22], [15, 24, 23]], [[27, 26, 80], [24, 82, 81]], [[13, 12, 21], [14, 11, 10]]]]],
[[[[[87, 86, 82], [43, 85, 84]], [[24, 23, 77], [21, 79, 78]], [[41, 40, 81], [42, 39, 38]]], [[[19, 18, 15], [18, 17, 16]], [[21, 20, 14], [17, 16, 15]], [[38, 37, 78], [39, 36, 35]]], [[[22, 21, 18], [21, 20, 19]], [[23, 22, 76], [20, 78, 77]], [[19, 18, 17], [20, 17, 16]]]],
[[[[88, 87, 83], [44, 86, 85]], [[25, 24, 78], [22, 80, 79]], [[42, 41, 82], [43, 40, 39]]], [[[18, 17, 14], [17, 16, 15]], [[20, 19, 13], [16, 15, 14]], [[30, 29, 77], [31, 28, 27]]], [[[18, 17, 11], [16, 16, 15]], [[19, 18, 12], [15, 14, 13]], [[14, 13, 10], [15, 12, 9]]]],
[[[[86, 85, 81], [42, 84, 83]], [[23, 22, 76], [20, 78, 77]], [[40, 39, 80], [41, 38, 37]]], [[[20, 19, 16], [19, 18, 17]], [[22, 21, 15], [18, 17, 16]], [[39, 38, 79], [40, 37, 36]]], [[[21, 20, 17], [20, 19, 18]], [[22, 21, 75], [19, 77, 76]], [[18, 17, 16], [19, 16, 15]]]],
[[[[17, 16, 13], [16, 15, 14]], [[17, 16, 10], [13, 12, 11]], [[14, 13, 12], [15, 12, 11]]], [[[18, 17, 14], [17, 16, 15]], [[20, 19, 13], [16, 15, 14]], [[32, 31, 77], [33, 30, 29]]], [[[16, 15, 10], [14, 14, 13]], [[18, 17, 11], [14, 13, 12]], [[12, 11, 9], [13, 10, 8]]]]]]]

/-- The part of the rank table with values [1] at the first 1 sites. -/
def rkTbl_1 : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[105, 44, 45], [42, 43, 72]], [[101, 64, 65], [36, 37, 66]], [[40, 43, 44], [41, 42, 26]]], [[[104, 59, 60], [57, 58, 87]], [[36, 39, 40], [33, 34, 63]], [[37, 40, 41], [38, 39, 23]]], [[[28, 19, 20], [17, 18, 21]], [[29, 32, 33], [26, 27, 56]], [[15, 18, 19], [16, 17, 8]]]],
[[[[101, 49, 50], [47, 48, 77]], [[28, 31, 32], [25, 26, 55]], [[45, 48, 49], [46, 47, 31]]], [[[100, 48, 49], [46, 47, 76]], [[32, 35, 36], [29, 30, 59]], [[33, 36, 37], [34, 35, 19]]], [[[30, 21, 22], [19, 20, 23]], [[31, 34, 35], [28, 29, 58]], [[17, 20, 21], [18, 19, 10]]]],
[[[[105, 52, 53], [50, 51, 80]], [[105, 72, 73], [44, 45, 74]], [[48, 51, 52], [49, 50, 34]]], [[[26, 12, 13], [10, 11, 14]], [[35, 11, 12], [9, 10, 13]], [[36, 39, 40], [37, 38, 22]]], [[[27, 13, 14], [11, 12, 15]], [[28, 31, 32], [25, 26, 55]], [[9, 12, 13], [10, 11, 2]]]],
[[[[102, 57, 58], [55, 56, 85]], [[29, 32, 33], [26, 27, 56]], [[53, 56, 57], [54, 55, 46]]], [[[103, 58, 59], [56, 57, 86]], [[35, 38, 39], [32, 33, 62]], [[36, 39, 40], [37, 38, 22]]], [[[29, 20, 21], [18, 19, 22]], [[30, 33, 34], [27, 28, 57]], [[16, 19, 20], [17, 18, 9]]]]],
[[[[[105, 47, 48], [45, 46, 75]], [[104, 67, 68], [39, 40, 69]], [[43, 46, 47], [44, 45, 29]]], [[[105, 62, 63], [60, 61, 90]], [[39, 42, 43], [36, 37, 66]], [[40, 43, 44], [41, 42, 26]]], [[[102, 46, 47], [44, 45, 74]], [[103, 66, 67], [38, 39, 68]], [[42, 45, 46], [43, 44, 28]]]],
[[[[105, 50, 51], [48, 49, 78]], [[105, 70, 71], [42, 43, 72]], [[46, 49, 50], [47, 48, 32]]], [[[101, 49, 50], [47, 48, 77]], [[33, 36, 37], [30, 31, 60]], [[34, 37, 38], [35, 36, 20]]], [[[31, 24, 25], [22, 23, 26]], [[32, 35, 36], [29, 30, 59]], [[20, 23, 24], [21, 22, 15]]]],
[[[[105, 51, 52], [49, 50, 79]], [[105, 71, 72], [43, 44, 73]], [[47, 50, 51], [48, 49, 33]]], [[[25, 11, 12], [9, 10, 13]], [[34, 10, 11], [8, 9, 12]], [[35, 38, 39], [36, 37, 21]]], [[[26, 12, 13], [10, 11, 14]], [[27, 30, 31], [24, 25, 54]], [[8, 11, 12], [9, 10, 1]]]],
[[[[101, 46, 47], [44, 45, 74]], [[28, 31, 32], [25, 26, 55]], [[42, 45, 46], [43, 44, 28]]], [[[102, 57, 58], [55, 56, 85]], [[34, 37, 38], [31, 32, 61]], [[35, 38, 39], [36, 37, 21]]], [[[28, 19, 20], [17, 18, 21]], [[29, 32, 33], [26, 27, 56]], [[15, 18, 19], [16, 17, 8]]]]],
[[[[[105, 48, 49], [46, 47, 76]], [[105, 68, 69], [40, 41, 70]], [[44, 47, 48], [45, 46, 30]]], [[[105, 63, 64], [61, 62, 91]], [[40, 43, 44], [37, 38, 67]], [[41, 44, 45], [42, 43, 27]]], [[[103, 47, 48], [45, 46, 75]], [[104, 67, 68], [39, 40, 69]], [[43, 46, 47], [44, 45, 29]]]],
[[[[105, 49, 50], [47, 48, 77]], [[105, 69, 70], [41, 42, 71]], [[45, 48, 49], [46, 47, 31]]], [[[100, 48, 49], [46, 47, 76]], [[32, 35, 36], [29, 30, 59]], [[33, 36, 37], [34, 35, 19]]], [[[30, 23, 24], [21, 22, 25]], [[31, 34, 35], [28, 29, 58]], [[19, 22, 23], [20, 21, 14]]]],
[[[[104, 47, 48], [45, 46, 75]], [[105, 67, 68], [39, 40, 69]], [[43, 46, 47], [44, 45, 29]]], [[[105, 64, 65], [62, 63, 92]], [[41, 44, 45], [38, 39, 68]], [[42, 45, 46], [43, 44, 28]]], [[[105, 65, 66], [63, 64, 93]], [[105, 66, 67], [38, 39, 68]], [[42, 45, 46], [43, 44, 28]]]],
[[[[100, 45, 46], [43, 44, 73]], [[27, 30, 31], [24, 25, 54]], [[41, 44, 45], [42, 43, 27]]], [[[101, 56, 57], [54, 55, 84]], [[33, 36, 37], [30, 31, 60]], [[34, 37, 38], [35, 36, 20]]], [[[27, 18, 19], [16, 17, 20]], [[28, 31, 32], [25, 26, 55]], [[14, 17, 18], [15, 16, 7]]]]]],
[[[[[[105, 45, 46], [43, 44, 73]], [[102, 65, 66], [37, 38, 67]], [[41, 44, 45], [42, 43, 27]]], [[[105, 60, 61], [58, 59, 88]], [[37, 40, 41], [34, 35, 64]], [[38, 41, 42], [39, 40, 24]]], [[[100, 20, 21], [18, 19, 22]], [[101, 64, 65], [36, 37, 66]], [[16, 19, 20], [17, 18, 9]]]],
[[[[105, 57, 58], [55, 56, 85]], [[105, 77, 78], [49, 50, 79]], [[53, 56, 57], [54, 55, 39]]], [[[104, 56, 57], [54, 55, 84]], [[105, 81, 82], [53, 54, 83]], [[105, 105, 105], [105, 105, 27]]], [[[104, 22, 23], [20, 21, 24]], [[105, 80, 81], [52, 53, 82]], [[18, 21, 22], [19, 20, 11]]]],
[[[[105, 53, 54], [51, 52, 81]], [[105, 73, 74], [45, 46, 75]], [[49, 52, 53], [50, 51, 35]]], [[[98, 13, 14], [11, 12, 15]], [[36, 12, 13], [10, 11, 14]], [[37, 40, 41], [38, 39, 23]]], [[[99, 14, 15], [12, 13, 16]], [[100, 63, 64], [35, 36, 65]], [[10, 13, 14], [11, 12, 3]]]],
[[[[105, 58, 59], [56, 57, 86]], [[105, 78, 79], [50, 51, 80]], [[54, 57, 58], [55, 56, 47]]], [[[105, 59, 60], [57, 58, 87]], [[36, 39, 40], [33, 34, 63]], [[37, 40, 41], [38, 39, 23]]], [[[103, 21, 22], [19, 20, 23]], [[105, 79, 80], [51, 52, 81]], [[17, 20, 21], [18, 19, 10]]]]],
[[[[[105, 46, 47], [44, 45, 74]], [[103, 66, 67], [38, 39, 68]], [[42, 45, 46], [43, 44, 28]]], [[[105, 61, 62], [59, 60, 89]], [[38, 41, 42], [35, 36, 65]], [[39, 42, 43], [40, 41, 25]]], [[[101, 45, 46], [43, 44, 73]], [[102, 65, 66], [37, 38, 67]], [[41, 44, 45], [42, 43, 27]]]],
[[[[103, 49, 50], [47, 48, 77]], [[103, 69, 70], [41, 42, 71]], [[45, 48, 49], [46, 47, 31]]], [[[100, 48, 49], [46, 47, 76]], [[32, 35, 36], [29, 30, 59]], [[33, 36, 37], [34, 35, 19]]], [[[30, 21, 22], [19, 20, 23]], [[31, 34, 35], [28, 29, 58]], [[17, 20, 21], [18, 19, 10]]]],
[[[[104, 50, 51], [48, 49, 78]], [[104, 70, 71], [42, 43, 72]], [[46, 49, 50], [47, 48, 32]]], [[[24, 10, 11], [8, 9, 12]], [[33, 9, 10], [7, 8, 11]], [[34, 37, 38], [35, 36, 20]]], [[[25, 11, 12], [9, 10, 13]], [[26, 29, 30], [23, 24, 53]], [[7, 10, 11], [8, 9, 0]]]],
[[[[100, 45, 46], [43, 44, 73]], [[27, 30, 31], [24, 25, 54]], [[41, 44, 45], [42, 43, 27]]], [[[101, 56, 57], [54, 55, 84]], [[33, 36, 37], [30, 31, 60]], [[34, 37, 38], [35, 36, 20]]], [[[27, 18, 19], [16, 17, 20]], [[28, 31, 32], [25, 26, 55]], [[14, 17, 18], [15, 16, 7]]]]],
[[[[[105, 55, 56], [53, 54, 83]], [[105, 75, 76], [47, 48, 77]], [[51, 54, 55], [52, 53, 37]]], [[[101, 13, 14], [11, 12, 15]], [[47, 12, 13], [10, 11, 14]], [[48, 51, 52], [49, 50, 34]]], [[[103, 16, 17], [14, 15, 18]], [[104, 74, 75], [46, 47, 76]], [[12, 15, 16], [13, 14, 15]]]],
[[[[105, 56, 57], [54, 55, 84]], [[105, 76, 77], [48, 49, 78]], [[52, 55, 56], [53, 54, 38]]], [[[100, 12, 13], [10, 11, 14]], [[46, 11, 12], [9, 10, 13]], [[47, 50, 51], [48, 49, 26]]], [[[44, 9, 10], [7, 8, 14]], [[45, 10, 11], [8, 9, 12]], [[5, 8, 9], [6, 7, 8]]]],
[[[[105, 54, 55], [52, 53, 82]], [[105, 74, 75], [46, 47, 76]], [[50, 53, 54], [51, 52, 36]]], [[[102, 14, 15], [12, 13, 16]], [[48, 13, 14], [11, 12, 15]], [[49, 52, 53], [50, 51, 35]]], [[[103, 15, 16], [13, 14, 17]], [[104, 73, 74], [45, 46, 75]], [[11, 14, 15], [12, 13, 14]]]],
[[[[99, 11, 12], [9, 10, 13]], [[43, 8, 9], [6, 7, 10]], [[7, 10, 11], [8, 9, 10]]], [[[100, 12, 13], [10, 11, 14]], [[35, 11, 12], [9, 10, 13]], [[36, 39, 40], [37, 38, 22]]], [[[43, 8, 9], [6, 7, 12]], [[44, 9, 10], [7, 8, 11]], [[4, 7, 8], [5, 6, 7]]]]]]]

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `104` minus the length of the longest path that starts there
    and stays off the cycle; `104` is the maximum of these lengths. -/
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
    (List.range 8).all (fun j => decide (ms8.getD j 0 ≤ 4)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 8).all (fun i => (List.range 4).all (fun a =>
      (List.range (ms8.getD i 0)).all (fun x => (List.range 4).all (fun b =>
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

theorem split4 (rest : List Nat) (p : List Nat → Bool)
    (h0 : (enumerateConfigs rest).all (fun t => p (0 :: t)) = true)
    (h1 : (enumerateConfigs rest).all (fun t => p (1 :: t)) = true)
    (h2 : (enumerateConfigs rest).all (fun t => p (2 :: t)) = true)
    (h3 : (enumerateConfigs rest).all (fun t => p (3 :: t)) = true) :
    (enumerateConfigs (4 :: rest)).all p = true := by
  apply enumerateConfigs_all_cons
  intro v hv
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem pass_0_0_0_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_0_0_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_0_0_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_0_0_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 3 :: t)) = true := by big_check
theorem pass_0_0_1_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_0_1_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_0_1_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_0_1_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 3 :: t)) = true := by big_check
theorem pass_0_0_2_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_0_2_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_0_2_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_0_0_2_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 0 :: 2 :: 3 :: t)) = true := by big_check
theorem pass_0_1_0_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_1_0_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_1_0_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_1_0_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 3 :: t)) = true := by big_check
theorem pass_0_1_1_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_1_1_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_1_1_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_1_1_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 3 :: t)) = true := by big_check
theorem pass_0_1_2_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_1_2_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_1_2_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_0_1_2_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (0 :: 1 :: 2 :: 3 :: t)) = true := by big_check
theorem pass_1_0_0_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_0_0_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_0_0_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_0_0_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 3 :: t)) = true := by big_check
theorem pass_1_0_1_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_0_1_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_0_1_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_0_1_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 3 :: t)) = true := by big_check
theorem pass_1_0_2_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_0_2_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_0_2_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_0_2_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 0 :: 2 :: 3 :: t)) = true := by big_check
theorem pass_1_1_0_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_1_0_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_1_0_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_1_0_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 3 :: t)) = true := by big_check
theorem pass_1_1_1_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_1_1_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_1_1_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_1_1_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 3 :: t)) = true := by big_check
theorem pass_1_1_2_0 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_1_2_1 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_1_2_2 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_1_2_3 :
    (enumerateConfigs [3, 3, 2, 3]).all (fun t => stepChk (1 :: 1 :: 2 :: 3 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms8).all stepChk = true :=
  (split2 [2, 3, 4, 3, 3, 2, 3] stepChk
    (split2 [3, 4, 3, 3, 2, 3] (fun t => stepChk (0 :: t))
      (split3 [4, 3, 3, 2, 3] (fun t => stepChk (0 :: 0 :: t))
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 0 :: 0 :: t))
          pass_0_0_0_0
          pass_0_0_0_1
          pass_0_0_0_2
          pass_0_0_0_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 0 :: 1 :: t))
          pass_0_0_1_0
          pass_0_0_1_1
          pass_0_0_1_2
          pass_0_0_1_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 0 :: 2 :: t))
          pass_0_0_2_0
          pass_0_0_2_1
          pass_0_0_2_2
          pass_0_0_2_3))
      (split3 [4, 3, 3, 2, 3] (fun t => stepChk (0 :: 1 :: t))
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 1 :: 0 :: t))
          pass_0_1_0_0
          pass_0_1_0_1
          pass_0_1_0_2
          pass_0_1_0_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 1 :: 1 :: t))
          pass_0_1_1_0
          pass_0_1_1_1
          pass_0_1_1_2
          pass_0_1_1_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (0 :: 1 :: 2 :: t))
          pass_0_1_2_0
          pass_0_1_2_1
          pass_0_1_2_2
          pass_0_1_2_3)))
    (split2 [3, 4, 3, 3, 2, 3] (fun t => stepChk (1 :: t))
      (split3 [4, 3, 3, 2, 3] (fun t => stepChk (1 :: 0 :: t))
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 0 :: 0 :: t))
          pass_1_0_0_0
          pass_1_0_0_1
          pass_1_0_0_2
          pass_1_0_0_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 0 :: 1 :: t))
          pass_1_0_1_0
          pass_1_0_1_1
          pass_1_0_1_2
          pass_1_0_1_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 0 :: 2 :: t))
          pass_1_0_2_0
          pass_1_0_2_1
          pass_1_0_2_2
          pass_1_0_2_3))
      (split3 [4, 3, 3, 2, 3] (fun t => stepChk (1 :: 1 :: t))
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 1 :: 0 :: t))
          pass_1_1_0_0
          pass_1_1_0_1
          pass_1_1_0_2
          pass_1_1_0_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 1 :: 1 :: t))
          pass_1_1_1_0
          pass_1_1_1_1
          pass_1_1_1_2
          pass_1_1_1_3)
        (split4 [3, 3, 2, 3] (fun t => stepChk (1 :: 1 :: 2 :: t))
          pass_1_1_2_0
          pass_1_1_2_1
          pass_1_1_2_2
          pass_1_1_2_3))))

/-! ## From the checks to the predicates -/

theorem ms8_length : ms8.length = 8 := rfl

theorem ms8_prod : listProd ms8 = 2592 := by decide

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
  have hle : ∀ j, j < 8 → ms8.getD j 0 ≤ 4 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 8 - 1) % 8) 0 < 4 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms8.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 8) 0 < 4 :=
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

/-- `M_8 ≤ 2592`: some valid system on 8 sites has product 2592. -/
theorem M8_le_2592 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2592 :=
  ⟨ms8, ms8_length, hasValidSystem_ms8, ms8_prod⟩

#print axioms n8_valid
#print axioms M8_le_2592

end Absorber8
end TokenRing
