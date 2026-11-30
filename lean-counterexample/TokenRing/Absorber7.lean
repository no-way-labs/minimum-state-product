/-
  TokenRing.Absorber7

  A valid self-stabilizing system on `n = 7` sites.

  Alphabet sizes `ms7 = [3, 2, 2, 2, 3, 4, 3]`, product 864.
  Good cycle of length 52.

  Main statements:
    * `n7_valid : IsValidSelfStabilizingSystem gc7 ms7 det7`
    * `M7_le_864 :
        ∃ ms, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 864`

  GENERATED FILE.  Data source: `witnesses/witness_n7_p864.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace Absorber7, tag 7, small kernel, big kernel, prefix 4).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det7` is a total `DetFn 7` given by lookup in `tbl7`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      52 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 864 valid
      configurations (`enumerateConfigs ms7`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk7`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk7 y < rk7 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 4 sites into 24 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace Absorber7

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

/-- Alphabet sizes; the product is 864. -/
def ms7 : List Nat := [3, 2, 2, 2, 3, 4, 3]

/-- The 52 configurations of the good cycle, in cycle order. -/
def cyc7 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 0, 0, 0, 0],
  [2, 1, 0, 0, 0, 0, 0],
  [2, 1, 1, 0, 0, 0, 0],
  [2, 1, 1, 1, 0, 0, 0],
  [2, 1, 1, 1, 1, 0, 0],
  [2, 1, 1, 0, 1, 0, 0],
  [2, 1, 1, 0, 2, 0, 0],
  [2, 1, 1, 0, 2, 1, 0],
  [2, 1, 1, 0, 1, 1, 0],
  [2, 1, 1, 0, 1, 2, 0],
  [2, 1, 1, 0, 0, 2, 0],
  [2, 1, 1, 1, 0, 2, 0],
  [2, 1, 1, 1, 2, 2, 0],
  [2, 1, 1, 1, 2, 0, 0],
  [2, 1, 1, 1, 2, 1, 0],
  [2, 1, 1, 1, 0, 1, 0],
  [2, 1, 1, 1, 0, 3, 0],
  [2, 1, 1, 1, 0, 3, 1],
  [2, 1, 1, 1, 0, 0, 1],
  [2, 1, 1, 1, 1, 0, 1],
  [2, 1, 1, 0, 1, 0, 1],
  [2, 1, 1, 0, 2, 0, 1],
  [2, 1, 1, 0, 2, 2, 1],
  [2, 1, 1, 0, 2, 2, 2],
  [0, 1, 1, 0, 2, 2, 2],
  [0, 1, 1, 0, 2, 2, 0],
  [0, 1, 1, 0, 2, 0, 0],
  [0, 1, 1, 0, 2, 1, 0],
  [0, 1, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 2, 0],
  [0, 1, 1, 0, 0, 2, 0],
  [0, 1, 1, 1, 0, 2, 0],
  [0, 1, 1, 1, 2, 2, 0],
  [0, 1, 1, 1, 2, 0, 0],
  [0, 1, 1, 1, 2, 1, 0],
  [0, 1, 1, 1, 0, 1, 0],
  [0, 1, 1, 1, 0, 3, 0],
  [0, 1, 1, 1, 0, 3, 2],
  [0, 1, 1, 1, 0, 1, 2],
  [0, 1, 1, 1, 0, 1, 1],
  [1, 1, 1, 1, 0, 1, 1],
  [1, 0, 1, 1, 0, 1, 1],
  [1, 0, 0, 1, 0, 1, 1],
  [1, 0, 0, 0, 0, 1, 1],
  [1, 0, 0, 0, 1, 1, 1],
  [1, 0, 0, 0, 1, 3, 1],
  [1, 0, 0, 0, 0, 3, 1],
  [1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 2]
]

/-- `mov7[t]` is the site that moves between `cyc7[t]` and `cyc7[t + 1]`. -/
def mov7 : List Nat :=
  [0, 0, 1, 2, 3, 4, 3, 4, 5, 4, 5, 4, 3, 4, 5, 5, 4, 5, 6, 5, 4, 3, 4, 5, 6, 0, 6, 5, 5, 4, 5, 4, 3, 4, 5, 5, 4, 5, 6, 5, 6, 0, 1, 2, 3, 4, 5, 4, 5, 6, 0, 6]

/-- The good cycle. -/
def gc7 : GoodCycle := { configs := cyc7, movers := mov7, n := 7 }

/-- Rule table: `tbl7[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 7).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl7 : List (List (List (List Nat))) := [
  -- site 0: a < 3, x < 3, b < 2
  [[[1, 0], [2, 0], [2, 2]],
   [[1, 1], [1, 1], [2, 2]],
   [[0, 0], [0, 1], [2, 0]]],
  -- site 1: a < 3, x < 2, b < 2
  [[[0, 0], [0, 1]],
   [[0, 0], [0, 0]],
   [[1, 0], [1, 1]]],
  -- site 2: a < 2, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[1, 0], [1, 1]]],
  -- site 3: a < 2, x < 2, b < 3
  [[[0, 0, 0], [0, 0, 0]],
   [[1, 0, 0], [1, 0, 1]]],
  -- site 4: a < 2, x < 3, b < 4
  [[[0, 1, 0, 0], [2, 1, 0, 0], [2, 1, 2, 2]],
   [[1, 0, 2, 0], [1, 0, 0, 0], [2, 0, 2, 2]]],
  -- site 5: a < 3, x < 4, b < 3
  [[[0, 0, 0], [3, 1, 1], [2, 0, 1], [3, 0, 1]],
   [[0, 0, 0], [2, 3, 0], [2, 0, 0], [0, 3, 1]],
   [[1, 2, 0], [1, 1, 2], [0, 2, 2], [0, 0, 1]]],
  -- site 6: a < 4, x < 3, b < 3
  [[[0, 0, 0], [1, 2, 1], [0, 2, 0]],
   [[0, 0, 0], [1, 1, 0], [1, 0, 0]],
   [[0, 0, 0], [0, 0, 2], [0, 0, 2]],
   [[2, 0, 1], [1, 1, 1], [2, 0, 0]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det7 : DetFn 7 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl7.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 67

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `66` minus the length of the longest path that starts there
    and stays off the cycle; `66` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[67, 66, 67], [52, 62, 55], [63, 62, 54], [53, 65, 54]], [[58, 54, 57], [61, 63, 56], [62, 53, 53], [52, 64, 53]], [[59, 55, 58], [60, 62, 55], [58, 57, 57], [48, 54, 54]]], [[[56, 52, 55], [44, 61, 54], [40, 39, 39], [45, 51, 53]], [[57, 53, 56], [38, 49, 48], [39, 38, 38], [44, 50, 47]], [[42, 38, 41], [43, 60, 39], [41, 40, 40], [3, 37, 38]]]], [[[[30, 26, 29], [18, 22, 21], [38, 25, 20], [19, 25, 20]], [[33, 29, 32], [36, 23, 22], [37, 24, 19], [18, 24, 19]], [[34, 30, 33], [35, 22, 21], [33, 32, 32], [19, 29, 20]]], [[[31, 27, 30], [43, 60, 53], [39, 26, 38], [44, 26, 52]], [[32, 28, 31], [35, 22, 21], [36, 23, 18], [17, 23, 18]], [[41, 37, 40], [42, 59, 38], [40, 39, 39], [2, 36, 37]]]]],
[[[[[62, 24, 61], [16, 20, 19], [62, 23, 18], [17, 23, 18]], [[57, 27, 56], [60, 21, 20], [61, 22, 17], [16, 22, 17]], [[58, 28, 57], [59, 20, 19], [57, 30, 56], [17, 27, 18]]], [[[55, 23, 54], [15, 19, 18], [11, 8, 10], [16, 22, 17]], [[56, 26, 55], [9, 18, 17], [10, 7, 9], [15, 21, 16]], [[13, 8, 12], [14, 18, 10], [12, 9, 11], [2, 7, 9]]]], [[[[63, 25, 62], [17, 21, 20], [67, 24, 19], [18, 24, 19]], [[66, 28, 65], [67, 22, 21], [67, 23, 18], [17, 23, 18]], [[67, 29, 66], [67, 21, 20], [67, 31, 67], [18, 28, 19]]], [[[64, 26, 63], [67, 67, 67], [67, 25, 65], [67, 25, 67]], [[65, 27, 64], [65, 21, 20], [66, 22, 17], [16, 22, 17]], [[67, 36, 66], [67, 62, 61], [67, 38, 66], [59, 35, 60]]]]]],
[[[[[[67, 67, 67], [60, 67, 54], [64, 63, 53], [61, 67, 53]], [[59, 55, 56], [62, 67, 55], [63, 54, 52], [58, 67, 52]], [[60, 56, 57], [61, 66, 54], [59, 58, 56], [49, 55, 48]]], [[[57, 53, 54], [45, 67, 44], [41, 40, 38], [46, 52, 43]], [[58, 54, 55], [39, 50, 38], [40, 39, 37], [45, 51, 37]], [[43, 39, 40], [44, 65, 38], [42, 41, 39], [4, 38, 3]]]], [[[[31, 27, 28], [36, 23, 20], [39, 26, 19], [44, 26, 19]], [[34, 30, 31], [37, 24, 21], [38, 25, 18], [33, 25, 18]], [[35, 31, 32], [36, 23, 20], [34, 33, 31], [34, 30, 19]]], [[[32, 28, 29], [44, 67, 43], [40, 27, 37], [45, 27, 42]], [[33, 29, 30], [36, 23, 20], [37, 24, 17], [32, 24, 17]], [[42, 38, 39], [43, 64, 37], [41, 40, 38], [3, 37, 2]]]]],
[[[[[29, 25, 26], [15, 21, 14], [37, 24, 13], [16, 24, 13]], [[32, 28, 29], [35, 22, 19], [36, 23, 12], [15, 23, 12]], [[33, 29, 30], [34, 21, 18], [32, 31, 29], [16, 28, 15]]], [[[28, 24, 25], [14, 20, 13], [10, 9, 9], [15, 23, 12]], [[31, 27, 28], [8, 19, 7], [9, 8, 8], [14, 22, 6]], [[12, 9, 29], [13, 19, 9], [11, 10, 10], [1, 8, 0]]]], [[[[30, 26, 27], [16, 22, 15], [38, 25, 14], [17, 25, 14]], [[33, 29, 30], [36, 23, 20], [37, 24, 13], [16, 24, 13]], [[34, 30, 31], [35, 22, 19], [33, 32, 30], [17, 29, 16]]], [[[31, 27, 28], [43, 67, 42], [39, 26, 36], [44, 26, 41]], [[32, 28, 29], [35, 22, 19], [36, 23, 12], [15, 23, 12]], [[41, 37, 38], [42, 63, 36], [40, 39, 37], [2, 36, 1]]]]]],
[[[[[[67, 64, 59], [61, 60, 17], [65, 15, 16], [62, 63, 16]], [[60, 51, 54], [63, 61, 18], [64, 14, 15], [59, 62, 15]], [[61, 52, 55], [62, 60, 17], [60, 53, 54], [50, 51, 16]]], [[[58, 49, 52], [46, 45, 16], [42, 7, 8], [47, 48, 15]], [[59, 50, 53], [40, 39, 15], [41, 6, 7], [46, 47, 14]], [[44, 7, 10], [45, 44, 8], [43, 8, 9], [5, 6, 4]]]], [[[[32, 47, 31], [37, 36, 14], [40, 5, 6], [45, 46, 13]], [[35, 50, 34], [38, 37, 17], [39, 4, 5], [34, 45, 12]], [[36, 51, 35], [37, 36, 16], [35, 52, 53], [35, 50, 15]]], [[[33, 48, 32], [45, 44, 15], [41, 6, 7], [46, 47, 14]], [[34, 49, 33], [37, 36, 14], [38, 3, 4], [33, 44, 11]], [[43, 6, 9], [44, 43, 7], [42, 7, 8], [4, 5, 3]]]]],
[[[[[67, 65, 60], [62, 61, 18], [66, 16, 17], [63, 64, 17]], [[61, 52, 55], [64, 62, 19], [65, 15, 16], [60, 63, 16]], [[62, 53, 56], [63, 61, 18], [61, 54, 55], [51, 52, 17]]], [[[59, 50, 53], [47, 46, 17], [43, 8, 9], [48, 49, 16]], [[60, 51, 54], [41, 40, 16], [42, 7, 8], [47, 48, 15]], [[45, 8, 11], [46, 45, 9], [44, 9, 10], [6, 7, 5]]]], [[[[67, 66, 61], [63, 62, 19], [67, 17, 18], [64, 65, 18]], [[67, 67, 64], [67, 63, 20], [67, 16, 17], [63, 64, 17]], [[67, 67, 65], [67, 62, 19], [66, 67, 67], [65, 66, 18]]], [[[67, 67, 62], [67, 66, 66], [67, 63, 64], [67, 67, 65]], [[67, 67, 63], [65, 62, 19], [66, 15, 16], [62, 63, 16]], [[67, 63, 65], [67, 65, 60], [67, 64, 65], [61, 62, 59]]]]]]]

/-- Rank of a configuration. -/
def rk7 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2, a3, a4, a5, a6] =>
    ((((((rkTbl.getD a0 []).getD a1 []).getD a2 []).getD a3 []).getD a4 []).getD a5 []).getD a6 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc7.WellFormed = true := by small_check

theorem good_ok :
    gc7.configs.all (fun c =>
      (List.range 7).all (fun i => decide (c.getD i 0 < ms7.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc7.configs.length).all (fun t =>
      decide (det7 (gc7.movers.getD t 0)
          (GoodCycle.tripleAt gc7.n (gc7.configs.getD t []) (gc7.movers.getD t 0)) =
        (gc7.configs.getD ((t + 1) % gc7.configs.length) []).getD
          (gc7.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc7.configs.all (fun c =>
      decide ((privilegedSites gc7.n det7 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc7.configs.length).all (fun t =>
      decide (applyDet gc7.n det7 (gc7.configs.getD t []) (gc7.movers.getD t 0) ∈
        gc7.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc7.n).all (fun i => decide (i ∈ gc7.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 7).all (fun j => decide (ms7.getD j 0 ≤ 4)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 7).all (fun i => (List.range 4).all (fun a =>
      (List.range (ms7.getD i 0)).all (fun x => (List.range 4).all (fun b =>
        decide (det7 i [a, x, b] < ms7.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 7 det7 c ≠ [] ∧
    ((rk7 c = rkBig ∧ c ∈ cyc7) ∨
      (privilegedSites 7 det7 c).all
        (fun i => decide (rk7 c < rk7 (applyDet 7 det7 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 7 det7 c ≠ [] ∧
    ((rk7 c = rkBig ∧ c ∈ cyc7) ∨
      (privilegedSites 7 det7 c).all
        (fun i => decide (rk7 c < rk7 (applyDet 7 det7 c i))) = true) := by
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
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_0_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_0_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_0_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_1_0_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_1_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_1_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_1_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (0 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_0_0_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_0_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_0_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_0_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_1_0_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_1_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_1_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_1_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (1 :: 1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_2_0_0_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_2_0_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_2_0_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_2_0_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_2_1_0_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_2_1_0_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_2_1_1_0 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_2_1_1_1 :
    (enumerateConfigs [3, 4, 3]).all (fun t => stepChk (2 :: 1 :: 1 :: 1 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms7).all stepChk = true :=
  (split3 [2, 2, 2, 3, 4, 3] stepChk
    (split2 [2, 2, 3, 4, 3] (fun t => stepChk (0 :: t))
      (split2 [2, 3, 4, 3] (fun t => stepChk (0 :: 0 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (0 :: 0 :: 0 :: t))
          pass_0_0_0_0
          pass_0_0_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (0 :: 0 :: 1 :: t))
          pass_0_0_1_0
          pass_0_0_1_1))
      (split2 [2, 3, 4, 3] (fun t => stepChk (0 :: 1 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (0 :: 1 :: 0 :: t))
          pass_0_1_0_0
          pass_0_1_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (0 :: 1 :: 1 :: t))
          pass_0_1_1_0
          pass_0_1_1_1)))
    (split2 [2, 2, 3, 4, 3] (fun t => stepChk (1 :: t))
      (split2 [2, 3, 4, 3] (fun t => stepChk (1 :: 0 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (1 :: 0 :: 0 :: t))
          pass_1_0_0_0
          pass_1_0_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (1 :: 0 :: 1 :: t))
          pass_1_0_1_0
          pass_1_0_1_1))
      (split2 [2, 3, 4, 3] (fun t => stepChk (1 :: 1 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (1 :: 1 :: 0 :: t))
          pass_1_1_0_0
          pass_1_1_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (1 :: 1 :: 1 :: t))
          pass_1_1_1_0
          pass_1_1_1_1)))
    (split2 [2, 2, 3, 4, 3] (fun t => stepChk (2 :: t))
      (split2 [2, 3, 4, 3] (fun t => stepChk (2 :: 0 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (2 :: 0 :: 0 :: t))
          pass_2_0_0_0
          pass_2_0_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (2 :: 0 :: 1 :: t))
          pass_2_0_1_0
          pass_2_0_1_1))
      (split2 [2, 3, 4, 3] (fun t => stepChk (2 :: 1 :: t))
        (split2 [3, 4, 3] (fun t => stepChk (2 :: 1 :: 0 :: t))
          pass_2_1_0_0
          pass_2_1_0_1)
        (split2 [3, 4, 3] (fun t => stepChk (2 :: 1 :: 1 :: t))
          pass_2_1_1_0
          pass_2_1_1_1))))

/-! ## From the checks to the predicates -/

theorem ms7_length : ms7.length = 7 := rfl

theorem ms7_prod : listProd ms7 = 864 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 7 ms7 c) :
    c ∈ enumerateConfigs ms7 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms7_length]
  exact hc

theorem good7 : goodCycleForMs gc7 ms7 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt7 : DetExtendsCycle gc7 det7 := by
  intro t ht
  show det7 (gc7.movers.getD t 0)
      (GoodCycle.tripleAt gc7.n (gc7.configs.getD t []) (gc7.movers.getD t 0)) =
    (gc7.configs.getD ((t + 1) % gc7.configs.length) []).getD (gc7.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness7 : Liveness gc7.n ms7 det7 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood7 : MEAtGood gc7 det7 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure7 : Closure gc7 det7 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness7 : Fairness gc7 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc7 ms7 det7 y x) :
    rk7 y < rk7 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk7 x < k → Acc (BadStep gc7 ms7 det7) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk7 y < rk7 x := rank_step hyx
    omega

theorem convergence7 : Convergence gc7 ms7 det7 := by
  show WellFounded (BadStep gc7 ms7 det7)
  exact WellFounded.intro (fun x => acc_of_rank (rk7 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange7 : RuleInRange gc7.n ms7 det7 := by
  intro c hc i hi
  have hb : ∀ j, j < 7 → c.getD j 0 < ms7.getD j 0 := hc.2
  have hi' : i < 7 := hi
  have h1 : (i + 7 - 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 7 → ms7.getD j 0 ≤ 4 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 7 - 1) % 7) 0 < 4 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms7.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 7) 0 < 4 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 7 c i =
      [c.getD ((i + 7 - 1) % 7) 0, c.getD i 0, c.getD ((i + 1) % 7) 0] := rfl
  show det7 i (GoodCycle.tripleAt 7 c i) < ms7.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n7_valid : IsValidSelfStabilizingSystem gc7 ms7 det7 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good7, detExt7, liveness7, meAtGood7, closure7,
    fairness7, convergence7, ruleInRange7⟩

theorem hasValidSystem_ms7 : HasValidSystem ms7 := by
  unfold HasValidSystem
  exact ⟨gc7, det7, n7_valid⟩

/-- `M_7 ≤ 864`: some valid system on 7 sites has product 864. -/
theorem M7_le_864 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 864 :=
  ⟨ms7, ms7_length, hasValidSystem_ms7, ms7_prod⟩

#print axioms n7_valid
#print axioms M7_le_864

end Absorber7
end TokenRing
