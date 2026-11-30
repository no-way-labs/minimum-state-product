/-
  TokenRing.StripClb6

  A valid self-stabilizing system on `n = 6` sites.

  Alphabet sizes `ms6 = [2, 3, 3, 3, 3, 2]`, product 324 = 4 * 3 ^ 4.
  Good cycle of length 16.

  Main statements:
    * `n6_valid : IsValidSelfStabilizingSystem gc6 ms6 det6`
    * `M6_le_324 :
        ∃ ms, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 324`

  GENERATED FILE.  Data source: `witnesses/strip_clb_n6.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripClb6, tag 6, small kernel, big kernel, prefix 2).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det6` is a total `DetFn 6` given by lookup in `tbl6`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      16 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 324 valid
      configurations (`enumerateConfigs ms6`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk6`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk6 y < rk6 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 2 sites into 6 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace StripClb6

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

/-- Alphabet sizes; the product is 324. -/
def ms6 : List Nat := [2, 3, 3, 3, 3, 2]

/-- The 16 configurations of the good cycle, in cycle order. -/
def cyc6 : List (List Nat) := [
  [0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 0, 0],
  [1, 1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 2, 1],
  [1, 1, 1, 2, 2, 1],
  [1, 1, 2, 2, 2, 1],
  [1, 2, 2, 2, 2, 1],
  [0, 2, 2, 2, 2, 1],
  [0, 0, 2, 2, 2, 1],
  [0, 0, 0, 2, 2, 1],
  [0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 0, 1]
]

/-- `mov6[t]` is the site that moves between `cyc6[t]` and `cyc6[t + 1]`. -/
def mov6 : List Nat :=
  [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5]

/-- The good cycle. -/
def gc6 : GoodCycle := { configs := cyc6, movers := mov6, n := 6 }

/-- Rule table: `tbl6[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 6).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl6 : List (List (List (List Nat))) := [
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
  -- site 4: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [1, 2], [2, 2]]],
  -- site 5: a < 3, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[0, 1], [1, 1]],
   [[1, 1], [1, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det6 : DetFn 6 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl6.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 18

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `17` minus the length of the longest path that starts there
    and stays off the cycle; `17` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List (List Nat))))) :=
  [[[[[[18, 18], [11, 17], [10, 18]], [[8, 7], [9, 16], [7, 17]], [[10, 9], [8, 17], [9, 18]]], [[[5, 4], [0, 3], [0, 3]], [[6, 5], [7, 15], [5, 16]], [[4, 3], [6, 14], [8, 17]]], [[[13, 12], [5, 11], [5, 11]], [[6, 5], [7, 16], [5, 17]], [[9, 8], [7, 16], [8, 18]]]], [[[[14, 11], [10, 10], [3, 10]], [[7, 6], [8, 8], [2, 9]], [[6, 2], [4, 8], [2, 9]]], [[[15, 12], [13, 11], [4, 11]], [[16, 13], [17, 14], [5, 15]], [[7, 3], [5, 11], [6, 16]]], [[[12, 8], [4, 7], [2, 7]], [[5, 1], [6, 12], [4, 13]], [[8, 4], [6, 12], [7, 17]]]], [[[[17, 16], [10, 15], [9, 15]], [[7, 6], [8, 13], [6, 14]], [[7, 6], [5, 13], [6, 14]]], [[[5, 4], [4, 3], [2, 3]], [[6, 5], [7, 12], [5, 13]], [[4, 3], [5, 11], [6, 17]]], [[[12, 11], [4, 10], [4, 10]], [[5, 4], [6, 15], [4, 16]], [[8, 7], [6, 15], [7, 18]]]]],
[[[[[18, 14], [12, 13], [11, 13]], [[9, 6], [10, 11], [8, 12]], [[11, 2], [9, 10], [10, 12]]], [[[6, 3], [1, 2], [1, 2]], [[7, 4], [8, 9], [6, 10]], [[5, 1], [7, 8], [9, 11]]], [[[14, 8], [6, 7], [6, 7]], [[7, 1], [8, 9], [6, 10]], [[10, 1], [8, 9], [9, 11]]]], [[[[18, 15], [13, 14], [12, 14]], [[10, 9], [11, 12], [9, 13]], [[12, 3], [10, 11], [11, 13]]], [[[18, 16], [14, 15], [13, 15]], [[18, 17], [18, 18], [14, 18]], [[13, 4], [11, 12], [15, 18]]], [[[15, 9], [7, 8], [7, 8]], [[11, 2], [12, 13], [10, 14]], [[14, 5], [12, 13], [16, 18]]]], [[[[17, 13], [11, 12], [10, 12]], [[8, 5], [9, 10], [7, 11]], [[10, 1], [8, 9], [9, 11]]], [[[6, 3], [1, 2], [1, 2]], [[7, 4], [8, 9], [6, 10]], [[5, 2], [7, 8], [14, 16]]], [[[16, 10], [8, 9], [8, 9]], [[12, 3], [13, 14], [11, 15]], [[15, 6], [13, 14], [17, 18]]]]]]

/-- Rank of a configuration. -/
def rk6 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2, a3, a4, a5] =>
    (((((rkTbl.getD a0 []).getD a1 []).getD a2 []).getD a3 []).getD a4 []).getD a5 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc6.WellFormed = true := by small_check

theorem good_ok :
    gc6.configs.all (fun c =>
      (List.range 6).all (fun i => decide (c.getD i 0 < ms6.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc6.configs.length).all (fun t =>
      decide (det6 (gc6.movers.getD t 0)
          (GoodCycle.tripleAt gc6.n (gc6.configs.getD t []) (gc6.movers.getD t 0)) =
        (gc6.configs.getD ((t + 1) % gc6.configs.length) []).getD
          (gc6.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc6.configs.all (fun c =>
      decide ((privilegedSites gc6.n det6 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc6.configs.length).all (fun t =>
      decide (applyDet gc6.n det6 (gc6.configs.getD t []) (gc6.movers.getD t 0) ∈
        gc6.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc6.n).all (fun i => decide (i ∈ gc6.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 6).all (fun j => decide (ms6.getD j 0 ≤ 3)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 6).all (fun i => (List.range 3).all (fun a =>
      (List.range (ms6.getD i 0)).all (fun x => (List.range 3).all (fun b =>
        decide (det6 i [a, x, b] < ms6.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 6 det6 c ≠ [] ∧
    ((rk6 c = rkBig ∧ c ∈ cyc6) ∨
      (privilegedSites 6 det6 c).all
        (fun i => decide (rk6 c < rk6 (applyDet 6 det6 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 6 det6 c ≠ [] ∧
    ((rk6 c = rkBig ∧ c ∈ cyc6) ∨
      (privilegedSites 6 det6 c).all
        (fun i => decide (rk6 c < rk6 (applyDet 6 det6 c i))) = true) := by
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

theorem pass_0_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 0 :: t)) = true := by big_check
theorem pass_0_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 1 :: t)) = true := by big_check
theorem pass_0_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: 2 :: t)) = true := by big_check
theorem pass_1_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 0 :: t)) = true := by big_check
theorem pass_1_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 1 :: t)) = true := by big_check
theorem pass_1_2 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: 2 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms6).all stepChk = true :=
  (split2 [3, 3, 3, 3, 2] stepChk
    (split3 [3, 3, 3, 2] (fun t => stepChk (0 :: t))
      pass_0_0
      pass_0_1
      pass_0_2)
    (split3 [3, 3, 3, 2] (fun t => stepChk (1 :: t))
      pass_1_0
      pass_1_1
      pass_1_2))

/-! ## From the checks to the predicates -/

theorem ms6_length : ms6.length = 6 := rfl

theorem ms6_prod : listProd ms6 = 324 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 6 ms6 c) :
    c ∈ enumerateConfigs ms6 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms6_length]
  exact hc

theorem good6 : goodCycleForMs gc6 ms6 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt6 : DetExtendsCycle gc6 det6 := by
  intro t ht
  show det6 (gc6.movers.getD t 0)
      (GoodCycle.tripleAt gc6.n (gc6.configs.getD t []) (gc6.movers.getD t 0)) =
    (gc6.configs.getD ((t + 1) % gc6.configs.length) []).getD (gc6.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness6 : Liveness gc6.n ms6 det6 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood6 : MEAtGood gc6 det6 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure6 : Closure gc6 det6 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness6 : Fairness gc6 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc6 ms6 det6 y x) :
    rk6 y < rk6 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk6 x < k → Acc (BadStep gc6 ms6 det6) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk6 y < rk6 x := rank_step hyx
    omega

theorem convergence6 : Convergence gc6 ms6 det6 := by
  show WellFounded (BadStep gc6 ms6 det6)
  exact WellFounded.intro (fun x => acc_of_rank (rk6 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange6 : RuleInRange gc6.n ms6 det6 := by
  intro c hc i hi
  have hb : ∀ j, j < 6 → c.getD j 0 < ms6.getD j 0 := hc.2
  have hi' : i < 6 := hi
  have h1 : (i + 6 - 1) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 6 → ms6.getD j 0 ≤ 3 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 6 - 1) % 6) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms6.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 6) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 6 c i =
      [c.getD ((i + 6 - 1) % 6) 0, c.getD i 0, c.getD ((i + 1) % 6) 0] := rfl
  show det6 i (GoodCycle.tripleAt 6 c i) < ms6.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n6_valid : IsValidSelfStabilizingSystem gc6 ms6 det6 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good6, detExt6, liveness6, meAtGood6, closure6,
    fairness6, convergence6, ruleInRange6⟩

theorem hasValidSystem_ms6 : HasValidSystem ms6 := by
  unfold HasValidSystem
  exact ⟨gc6, det6, n6_valid⟩

/-- `M_6 ≤ 324`: some valid system on 6 sites has product 324. -/
theorem M6_le_324 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 324 :=
  ⟨ms6, ms6_length, hasValidSystem_ms6, ms6_prod⟩

#print axioms n6_valid
#print axioms M6_le_324

end StripClb6
end TokenRing
