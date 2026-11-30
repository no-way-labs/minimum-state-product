/-
  TokenRing.StripClb7

  A valid self-stabilizing system on `n = 7` sites.

  Alphabet sizes `ms7 = [2, 3, 3, 3, 3, 3, 2]`, product 972 = 4 * 3 ^ 5.
  Good cycle of length 19.

  Main statements:
    * `n7_valid : IsValidSelfStabilizingSystem gc7 ms7 det7`
    * `M7_le_972 :
        ∃ ms, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 972`

  GENERATED FILE.  Data source: `witnesses/strip_clb_n7.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripClb7, tag 7, small kernel, big kernel, prefix 3).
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
namespace StripClb7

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
   [[0, 0, 2], [1, 1, 2], [0, 2, 2]]],
  -- site 4: a < 3, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]],
   [[0, 0, 2], [1, 1, 2], [0, 2, 2]]],
  -- site 5: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [1, 2], [2, 2]]],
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
def rkBig : Nat := 27

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `26` minus the length of the longest path that starts there
    and stays off the cycle; `26` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List (List (List Nat)))))) :=
  [[[[[[[27, 27], [19, 26], [17, 27]], [[16, 15], [17, 25], [15, 26]], [[16, 15], [14, 26], [16, 27]]], [[[13, 12], [8, 11], [8, 11]], [[14, 13], [15, 24], [13, 25]], [[12, 11], [13, 23], [15, 26]]], [[[19, 18], [8, 17], [8, 17]], [[14, 13], [15, 25], [13, 26]], [[15, 14], [13, 25], [15, 27]]]], [[[[10, 9], [5, 8], [5, 8]], [[2, 1], [3, 6], [1, 7]], [[6, 5], [3, 6], [4, 7]]], [[[11, 10], [6, 9], [6, 9]], [[12, 11], [13, 23], [11, 24]], [[7, 6], [11, 22], [13, 25]]], [[[9, 8], [4, 7], [4, 7]], [[11, 10], [12, 22], [10, 23]], [[8, 7], [12, 24], [14, 26]]]], [[[[22, 21], [14, 20], [13, 20]], [[11, 10], [12, 18], [10, 19]], [[12, 11], [10, 18], [12, 19]]], [[[11, 10], [3, 9], [3, 9]], [[12, 11], [13, 24], [11, 25]], [[10, 9], [11, 23], [13, 26]]], [[[18, 17], [7, 16], [7, 16]], [[13, 12], [14, 24], [12, 25]], [[14, 13], [12, 24], [14, 27]]]]],
[[[[[22, 18], [18, 17], [7, 17]], [[15, 14], [16, 15], [6, 16]], [[9, 5], [7, 15], [6, 16]]], [[[12, 11], [7, 10], [3, 10]], [[13, 12], [14, 13], [4, 14]], [[8, 4], [6, 12], [5, 15]]], [[[15, 11], [4, 10], [3, 10]], [[10, 6], [11, 13], [4, 14]], [[8, 4], [6, 14], [5, 15]]]], [[[[23, 19], [21, 18], [8, 18]], [[18, 15], [19, 16], [7, 17]], [[10, 6], [8, 16], [7, 17]]], [[[24, 20], [22, 19], [9, 19]], [[25, 21], [26, 22], [10, 23]], [[11, 7], [9, 18], [11, 24]]], [[[16, 12], [5, 11], [4, 11]], [[11, 7], [12, 19], [9, 20]], [[12, 8], [10, 19], [12, 25]]]], [[[[21, 17], [13, 16], [6, 16]], [[10, 6], [11, 14], [5, 15]], [[8, 1], [6, 12], [5, 15]]], [[[10, 6], [2, 5], [2, 5]], [[11, 7], [12, 20], [9, 21]], [[9, 5], [8, 17], [10, 22]]], [[[17, 13], [6, 12], [5, 12]], [[12, 8], [13, 20], [11, 21]], [[13, 9], [11, 20], [13, 26]]]]],
[[[[[26, 25], [18, 24], [16, 24]], [[15, 14], [16, 22], [14, 23]], [[15, 14], [13, 22], [15, 23]]], [[[12, 11], [7, 10], [7, 10]], [[13, 12], [14, 20], [12, 21]], [[11, 10], [12, 19], [14, 22]]], [[[16, 15], [5, 14], [5, 14]], [[11, 10], [12, 20], [10, 21]], [[12, 11], [10, 21], [12, 22]]]], [[[[10, 9], [5, 8], [5, 8]], [[9, 5], [12, 6], [4, 7]], [[6, 5], [8, 6], [4, 7]]], [[[11, 10], [6, 9], [6, 9]], [[12, 11], [13, 19], [10, 20]], [[7, 6], [9, 18], [11, 21]]], [[[9, 8], [4, 7], [4, 7]], [[11, 10], [12, 18], [9, 19]], [[8, 7], [10, 22], [12, 26]]]], [[[[21, 20], [13, 19], [12, 19]], [[10, 9], [11, 17], [9, 18]], [[11, 10], [9, 17], [11, 18]]], [[[10, 9], [2, 8], [2, 8]], [[11, 10], [12, 23], [10, 24]], [[9, 8], [10, 22], [12, 25]]], [[[17, 16], [6, 15], [6, 15]], [[12, 11], [13, 23], [11, 24]], [[13, 12], [11, 23], [13, 27]]]]]],
[[[[[[27, 22], [20, 21], [18, 21]], [[17, 14], [18, 19], [16, 20]], [[17, 5], [15, 16], [17, 20]]], [[[14, 11], [9, 10], [9, 10]], [[15, 12], [16, 17], [14, 18]], [[13, 4], [14, 15], [16, 19]]], [[[20, 11], [9, 10], [9, 10]], [[15, 6], [16, 17], [14, 18]], [[16, 4], [14, 15], [16, 19]]]], [[[[11, 8], [6, 7], [6, 7]], [[3, 0], [4, 5], [2, 6]], [[7, 1], [4, 5], [5, 6]]], [[[12, 9], [7, 8], [7, 8]], [[13, 10], [14, 15], [12, 16]], [[8, 2], [12, 13], [14, 17]]], [[[10, 7], [5, 6], [5, 6]], [[12, 5], [13, 14], [11, 15]], [[9, 3], [13, 14], [15, 18]]]], [[[[23, 17], [15, 16], [14, 16]], [[12, 6], [13, 14], [11, 15]], [[13, 1], [11, 12], [13, 15]]], [[[12, 6], [4, 5], [4, 5]], [[13, 7], [14, 15], [12, 16]], [[11, 2], [12, 13], [14, 17]]], [[[19, 10], [8, 9], [8, 9]], [[14, 5], [15, 16], [13, 17]], [[15, 3], [13, 14], [15, 18]]]]],
[[[[[27, 23], [21, 22], [19, 22]], [[18, 17], [19, 20], [17, 21]], [[18, 6], [16, 17], [18, 21]]], [[[15, 14], [12, 13], [12, 13]], [[16, 15], [17, 18], [15, 19]], [[14, 5], [15, 16], [17, 20]]], [[[21, 12], [10, 11], [10, 11]], [[16, 7], [17, 18], [15, 19]], [[17, 5], [15, 16], [17, 20]]]], [[[[27, 24], [22, 23], [20, 23]], [[19, 18], [20, 21], [18, 22]], [[19, 7], [17, 18], [19, 22]]], [[[27, 25], [23, 24], [21, 24]], [[27, 26], [27, 27], [22, 27]], [[20, 8], [18, 19], [23, 27]]], [[[22, 13], [11, 12], [11, 12]], [[18, 8], [19, 20], [17, 21]], [[21, 9], [19, 20], [24, 27]]]], [[[[24, 18], [16, 17], [15, 17]], [[13, 7], [14, 15], [12, 16]], [[14, 2], [12, 13], [14, 16]]], [[[18, 7], [5, 6], [5, 6]], [[19, 8], [20, 21], [18, 22]], [[17, 6], [17, 18], [22, 23]]], [[[23, 14], [12, 13], [12, 13]], [[19, 9], [20, 21], [18, 22]], [[22, 10], [20, 21], [25, 27]]]]],
[[[[[26, 21], [19, 20], [17, 20]], [[16, 13], [17, 18], [15, 19]], [[16, 4], [14, 15], [16, 19]]], [[[13, 10], [8, 9], [8, 9]], [[14, 11], [15, 16], [13, 17]], [[12, 3], [13, 14], [15, 18]]], [[[19, 10], [8, 9], [8, 9]], [[14, 5], [15, 16], [13, 17]], [[15, 3], [13, 14], [15, 18]]]], [[[[11, 8], [6, 7], [6, 7]], [[3, 2], [4, 5], [2, 6]], [[7, 1], [4, 5], [5, 6]]], [[[12, 9], [7, 8], [7, 8]], [[13, 10], [14, 15], [12, 16]], [[8, 2], [12, 13], [14, 17]]], [[[10, 7], [5, 6], [5, 6]], [[12, 7], [13, 14], [11, 15]], [[9, 6], [18, 19], [23, 25]]]], [[[[25, 19], [17, 18], [16, 18]], [[14, 8], [15, 16], [13, 17]], [[15, 3], [13, 14], [15, 17]]], [[[19, 8], [6, 7], [6, 7]], [[20, 9], [21, 22], [19, 23]], [[18, 7], [20, 21], [23, 24]]], [[[24, 15], [13, 14], [13, 14]], [[20, 10], [21, 22], [19, 23]], [[23, 11], [21, 22], [26, 27]]]]]]]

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

end StripClb7
end TokenRing
