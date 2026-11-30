/-
  TokenRing.StripCup2_7

  A valid self-stabilizing system on `n = 7` sites.

  Alphabet sizes `ms7 = [2, 3, 3, 3, 3, 3, 2]`, product 972 = 4 * 3 ^ 5.
  Good cycle of length 19.

  Main statements:
    * `n7_valid : IsValidSelfStabilizingSystem gc7 ms7 det7`
    * `M7_le_972 :
        ∃ ms, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 972`

  GENERATED FILE.  Data source: `witnesses/strip_cup2_n7.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripCup2_7, tag 7, small kernel, big kernel, prefix 3).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det7` is a total `DetFn 7` given by lookup in `tbl7`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      19 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 972 valid
      configurations (`enumerateConfigs ms7`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk7`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk7 y < rk7 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 3 sites into 18 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace StripCup2_7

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

/-- Alphabet sizes; the product is 972. -/
def ms7 : List Nat := [2, 3, 3, 3, 3, 3, 2]

/-- The 19 configurations of the good cycle, in cycle order. -/
def cyc7 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 0, 0],
  [1, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 2, 2, 2, 1],
  [1, 1, 2, 2, 2, 2, 1],
  [1, 2, 2, 2, 2, 2, 1],
  [0, 2, 2, 2, 2, 2, 1],
  [0, 0, 2, 2, 2, 2, 1],
  [0, 0, 0, 2, 2, 2, 1],
  [0, 0, 0, 0, 2, 2, 1],
  [0, 0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 0, 0, 1]
]

/-- `mov7[t]` is the site that moves between `cyc7[t]` and `cyc7[t + 1]`. -/
def mov7 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6]

/-- The good cycle. -/
def gc7 : GoodCycle := { configs := cyc7, movers := mov7, n := 7 }

/-- Rule table: `tbl7[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 7).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl7 : List (List (List (List Nat))) := [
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
  -- site 5: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [0, 2], [2, 2]]],
  -- site 6: a < 3, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[0, 1], [1, 1]],
   [[1, 1], [1, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det7 : DetFn 7 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl7.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 30

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `29` minus the length of the longest path that starts there
    and stays off the cycle; `29` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[30, 30], [22, 29], [20, 30]], [[19, 18], [20, 28], [18, 29]], [[19, 18], [17, 29], [19, 30]]], [[[16, 15], [11, 14], [11, 14]], [[17, 16], [18, 27], [16, 28]], [[15, 14], [14, 26], [18, 29]]], [[[22, 21], [11, 20], [11, 20]], [[9, 8], [10, 19], [8, 29]], [[18, 17], [16, 28], [18, 30]]]], [[[[13, 12], [8, 11], [8, 11]], [[5, 4], [6, 9], [4, 10]], [[9, 8], [6, 9], [7, 10]]], [[[14, 13], [9, 12], [9, 12]], [[15, 14], [16, 26], [14, 27]], [[10, 9], [9, 25], [16, 28]]], [[[12, 11], [7, 10], [7, 10]], [[5, 4], [6, 9], [4, 26]], [[11, 10], [10, 27], [17, 29]]]], [[[[25, 24], [17, 23], [16, 23]], [[14, 13], [15, 21], [13, 22]], [[15, 14], [13, 21], [15, 22]]], [[[12, 11], [4, 10], [4, 10]], [[13, 12], [14, 20], [12, 21]], [[11, 10], [10, 19], [16, 29]]], [[[21, 20], [10, 19], [10, 19]], [[8, 7], [9, 18], [7, 28]], [[17, 16], [15, 27], [17, 30]]]]],
[[[[[25, 21], [21, 20], [10, 20]], [[18, 17], [19, 18], [9, 19]], [[12, 8], [10, 18], [9, 19]]], [[[15, 14], [10, 13], [6, 13]], [[16, 15], [17, 16], [7, 17]], [[11, 7], [9, 15], [8, 18]]], [[[18, 14], [7, 13], [6, 13]], [[5, 1], [6, 12], [4, 17]], [[11, 7], [9, 17], [8, 18]]]], [[[[26, 22], [24, 21], [11, 21]], [[21, 18], [22, 19], [10, 20]], [[13, 9], [11, 19], [10, 20]]], [[[27, 23], [25, 22], [12, 22]], [[28, 24], [29, 25], [13, 26]], [[14, 10], [12, 21], [14, 27]]], [[[19, 15], [8, 14], [7, 14]], [[6, 2], [7, 13], [5, 23]], [[15, 11], [13, 22], [15, 28]]]], [[[[24, 20], [16, 19], [9, 19]], [[13, 9], [14, 17], [8, 18]], [[11, 4], [9, 15], [8, 18]]], [[[11, 7], [3, 6], [3, 6]], [[12, 8], [13, 16], [7, 17]], [[10, 6], [9, 15], [13, 25]]], [[[20, 16], [9, 15], [8, 15]], [[7, 3], [8, 14], [6, 24]], [[16, 12], [14, 23], [16, 29]]]]],
[[[[[29, 28], [21, 27], [19, 27]], [[18, 17], [19, 25], [17, 26]], [[18, 17], [16, 25], [18, 26]]], [[[15, 14], [10, 13], [10, 13]], [[16, 15], [17, 23], [15, 24]], [[14, 13], [13, 22], [17, 25]]], [[[19, 18], [8, 17], [8, 17]], [[6, 5], [7, 16], [5, 24]], [[15, 14], [13, 24], [15, 25]]]], [[[[13, 12], [8, 11], [8, 11]], [[12, 8], [15, 9], [7, 10]], [[9, 8], [8, 9], [7, 10]]], [[[14, 13], [9, 12], [9, 12]], [[15, 14], [16, 22], [13, 23]], [[10, 9], [9, 21], [14, 24]]], [[[12, 11], [7, 10], [7, 10]], [[5, 4], [6, 9], [4, 22]], [[11, 10], [10, 25], [15, 29]]]], [[[[24, 23], [16, 22], [15, 22]], [[13, 12], [14, 20], [12, 21]], [[14, 13], [12, 20], [14, 21]]], [[[11, 10], [3, 9], [3, 9]], [[12, 11], [13, 19], [11, 20]], [[10, 9], [9, 18], [15, 28]]], [[[20, 19], [9, 18], [9, 18]], [[7, 6], [8, 17], [6, 27]], [[16, 15], [14, 26], [16, 30]]]]]],
[[[[[[30, 25], [23, 24], [21, 24]], [[20, 17], [21, 22], [19, 23]], [[20, 8], [18, 19], [20, 23]]], [[[17, 14], [12, 13], [12, 13]], [[18, 15], [19, 20], [17, 21]], [[16, 7], [15, 18], [19, 22]]], [[[23, 14], [12, 13], [12, 13]], [[10, 1], [11, 12], [9, 21]], [[19, 7], [17, 18], [19, 22]]]], [[[[14, 11], [9, 10], [9, 10]], [[6, 3], [7, 8], [5, 9]], [[10, 4], [7, 8], [8, 9]]], [[[15, 12], [10, 11], [10, 11]], [[16, 13], [17, 18], [15, 19]], [[11, 5], [10, 16], [17, 20]]], [[[13, 10], [8, 9], [8, 9]], [[6, 0], [7, 8], [5, 18]], [[12, 6], [11, 17], [18, 21]]]], [[[[26, 20], [18, 19], [17, 19]], [[15, 9], [16, 17], [14, 18]], [[16, 4], [14, 15], [16, 18]]], [[[13, 7], [5, 6], [5, 6]], [[14, 8], [15, 16], [13, 17]], [[12, 5], [11, 15], [17, 20]]], [[[22, 13], [11, 12], [11, 12]], [[9, 0], [10, 11], [8, 20]], [[18, 6], [16, 17], [18, 21]]]]],
[[[[[30, 26], [24, 25], [22, 25]], [[21, 20], [22, 23], [20, 24]], [[21, 9], [19, 20], [21, 24]]], [[[18, 17], [15, 16], [15, 16]], [[19, 18], [20, 21], [18, 22]], [[17, 8], [16, 19], [20, 23]]], [[[24, 15], [13, 14], [13, 14]], [[11, 2], [12, 13], [10, 22]], [[20, 8], [18, 19], [20, 23]]]], [[[[30, 27], [25, 26], [23, 26]], [[22, 21], [23, 24], [21, 25]], [[22, 10], [20, 21], [22, 25]]], [[[30, 28], [26, 27], [24, 27]], [[30, 29], [30, 30], [25, 30]], [[23, 11], [21, 22], [26, 30]]], [[[25, 16], [14, 15], [14, 15]], [[12, 3], [13, 14], [11, 24]], [[24, 12], [22, 23], [27, 30]]]], [[[[27, 21], [19, 20], [18, 20]], [[16, 10], [17, 18], [15, 19]], [[17, 5], [15, 16], [17, 19]]], [[[14, 8], [6, 7], [6, 7]], [[15, 9], [16, 17], [14, 18]], [[13, 7], [12, 16], [25, 26]]], [[[26, 17], [15, 16], [15, 16]], [[13, 4], [14, 15], [12, 25]], [[25, 13], [23, 24], [28, 30]]]]],
[[[[[29, 24], [22, 23], [20, 23]], [[19, 16], [20, 21], [18, 22]], [[19, 7], [17, 18], [19, 22]]], [[[16, 13], [11, 12], [11, 12]], [[17, 14], [18, 19], [16, 20]], [[15, 6], [14, 17], [18, 21]]], [[[22, 13], [11, 12], [11, 12]], [[9, 0], [10, 11], [8, 20]], [[18, 6], [16, 17], [18, 21]]]], [[[[14, 11], [9, 10], [9, 10]], [[6, 5], [7, 8], [5, 9]], [[10, 4], [7, 8], [8, 9]]], [[[15, 12], [10, 11], [10, 11]], [[16, 13], [17, 18], [15, 19]], [[11, 5], [10, 16], [17, 20]]], [[[13, 10], [8, 9], [8, 9]], [[6, 2], [7, 8], [5, 18]], [[12, 9], [11, 22], [26, 28]]]], [[[[28, 22], [20, 21], [19, 21]], [[17, 11], [18, 19], [16, 20]], [[18, 6], [16, 17], [18, 20]]], [[[15, 9], [7, 8], [7, 8]], [[16, 10], [17, 18], [15, 19]], [[14, 8], [13, 17], [26, 27]]], [[[27, 18], [16, 17], [16, 17]], [[14, 5], [15, 16], [13, 26]], [[26, 14], [24, 25], [29, 30]]]]]]]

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
    (List.range 7).all (fun j => decide (ms7.getD j 0 ≤ 3)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 7).all (fun i => (List.range 3).all (fun a =>
      (List.range (ms7.getD i 0)).all (fun x => (List.range 3).all (fun b =>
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

theorem pass_0_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_0_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_0_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_0_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_0_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_0_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_0_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_0_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_0_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: 2 :: t)) = true := by big_check
theorem pass_1_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 0 :: t)) = true := by big_check
theorem pass_1_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 1 :: t)) = true := by big_check
theorem pass_1_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: 2 :: t)) = true := by big_check
theorem pass_1_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 0 :: t)) = true := by big_check
theorem pass_1_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 1 :: t)) = true := by big_check
theorem pass_1_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: 2 :: t)) = true := by big_check
theorem pass_1_2_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 0 :: t)) = true := by big_check
theorem pass_1_2_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 1 :: t)) = true := by big_check
theorem pass_1_2_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: 2 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms7).all stepChk = true :=
  (split2 [3, 3, 3, 3, 3, 2] stepChk
    (split3 [3, 3, 3, 3, 2] (fun t => stepChk (0 :: t))
      (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 0 :: t))
        pass_0_0_0
        pass_0_0_1
        pass_0_0_2)
      (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 1 :: t))
        pass_0_1_0
        pass_0_1_1
        pass_0_1_2)
      (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: 2 :: t))
        pass_0_2_0
        pass_0_2_1
        pass_0_2_2))
    (split3 [3, 3, 3, 3, 2] (fun t => stepChk (1 :: t))
      (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 0 :: t))
        pass_1_0_0
        pass_1_0_1
        pass_1_0_2)
      (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 1 :: t))
        pass_1_1_0
        pass_1_1_1
        pass_1_1_2)
      (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: 2 :: t))
        pass_1_2_0
        pass_1_2_1
        pass_1_2_2)))

/-! ## From the checks to the predicates -/

theorem ms7_length : ms7.length = 7 := rfl

theorem ms7_prod : listProd ms7 = 972 := by decide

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
  have hle : ∀ j, j < 7 → ms7.getD j 0 ≤ 3 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 7 - 1) % 7) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms7.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 7) 0 < 3 :=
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

/-- `M_7 ≤ 972`: some valid system on 7 sites has product 972. -/
theorem M7_le_972 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 972 :=
  ⟨ms7, ms7_length, hasValidSystem_ms7, ms7_prod⟩

#print axioms n7_valid
#print axioms M7_le_972

end StripCup2_7
end TokenRing
