/-
  TokenRing.StripCup2_5

  A valid self-stabilizing system on `n = 5` sites.

  Alphabet sizes `ms5 = [2, 3, 3, 3, 2]`, product 108 = 4 * 3 ^ 3.
  Good cycle of length 13.

  Main statements:
    * `n5_valid : IsValidSelfStabilizingSystem gc5 ms5 det5`
    * `M5_le_108 :
        ∃ ms, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 108`

  GENERATED FILE.  Data source: `witnesses/strip_cup2_n5.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripCup2_5, tag 5, small kernel, big kernel, prefix 1).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det5` is a total `DetFn 5` given by lookup in `tbl5`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      13 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 108 valid
      configurations (`enumerateConfigs ms5`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk5`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk5 y < rk5 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`,
      split by the values of the first 1 sites into 2 theorems, so that the
      kernel releases its reduction caches between them.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace StripCup2_5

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

/-- Alphabet sizes; the product is 108. -/
def ms5 : List Nat := [2, 3, 3, 3, 2]

/-- The 13 configurations of the good cycle, in cycle order. -/
def cyc5 : List (List Nat) := [
  [0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0],
  [1, 1, 0, 0, 0],
  [1, 1, 1, 0, 0],
  [1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1],
  [1, 1, 1, 2, 1],
  [1, 1, 2, 2, 1],
  [1, 2, 2, 2, 1],
  [0, 2, 2, 2, 1],
  [0, 0, 2, 2, 1],
  [0, 0, 0, 2, 1],
  [0, 0, 0, 0, 1]
]

/-- `mov5[t]` is the site that moves between `cyc5[t]` and `cyc5[t + 1]`. -/
def mov5 : List Nat :=
  [0, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3, 4]

/-- The good cycle. -/
def gc5 : GoodCycle := { configs := cyc5, movers := mov5, n := 5 }

/-- Rule table: `tbl5[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 5).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl5 : List (List (List (List Nat))) := [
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
  -- site 3: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [0, 2], [2, 2]]],
  -- site 4: a < 3, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[0, 1], [1, 1]],
   [[1, 1], [1, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det5 : DetFn 5 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl5.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 11

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `10` minus the length of the longest path that starts there
    and stays off the cycle; `10` is the maximum of these lengths. -/
def rkTbl : List (List (List (List (List Nat)))) :=
  [[[[[11, 11], [5, 10], [5, 11]], [[2, 1], [3, 9], [1, 10]], [[6, 5], [3, 10], [4, 11]]], [[[8, 6], [4, 5], [1, 5]], [[9, 7], [10, 8], [2, 9]], [[5, 1], [2, 6], [3, 10]]], [[[10, 9], [4, 8], [2, 8]], [[2, 1], [3, 7], [1, 10]], [[5, 4], [2, 9], [3, 11]]]], [[[[11, 8], [6, 7], [6, 7]], [[3, 0], [4, 5], [2, 6]], [[7, 1], [4, 5], [5, 6]]], [[[11, 9], [7, 8], [7, 8]], [[11, 10], [11, 11], [8, 11]], [[8, 2], [6, 7], [9, 11]]], [[[10, 7], [5, 6], [5, 6]], [[3, 0], [4, 5], [2, 9]], [[9, 3], [7, 8], [10, 11]]]]]

/-- Rank of a configuration. -/
def rk5 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2, a3, a4] =>
    ((((rkTbl.getD a0 []).getD a1 []).getD a2 []).getD a3 []).getD a4 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc5.WellFormed = true := by small_check

theorem good_ok :
    gc5.configs.all (fun c =>
      (List.range 5).all (fun i => decide (c.getD i 0 < ms5.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc5.configs.length).all (fun t =>
      decide (det5 (gc5.movers.getD t 0)
          (GoodCycle.tripleAt gc5.n (gc5.configs.getD t []) (gc5.movers.getD t 0)) =
        (gc5.configs.getD ((t + 1) % gc5.configs.length) []).getD
          (gc5.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc5.configs.all (fun c =>
      decide ((privilegedSites gc5.n det5 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc5.configs.length).all (fun t =>
      decide (applyDet gc5.n det5 (gc5.configs.getD t []) (gc5.movers.getD t 0) ∈
        gc5.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc5.n).all (fun i => decide (i ∈ gc5.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 5).all (fun j => decide (ms5.getD j 0 ≤ 3)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 5).all (fun i => (List.range 3).all (fun a =>
      (List.range (ms5.getD i 0)).all (fun x => (List.range 3).all (fun b =>
        decide (det5 i [a, x, b] < ms5.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 5 det5 c ≠ [] ∧
    ((rk5 c = rkBig ∧ c ∈ cyc5) ∨
      (privilegedSites 5 det5 c).all
        (fun i => decide (rk5 c < rk5 (applyDet 5 det5 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 5 det5 c ≠ [] ∧
    ((rk5 c = rkBig ∧ c ∈ cyc5) ∨
      (privilegedSites 5 det5 c).all
        (fun i => decide (rk5 c < rk5 (applyDet 5 det5 c i))) = true) := by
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

theorem pass_0 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (0 :: t)) = true := by big_check
theorem pass_1 :
    (enumerateConfigs [3, 3, 3, 2]).all (fun t => stepChk (1 :: t)) = true := by big_check

theorem pass_ok : (enumerateConfigs ms5).all stepChk = true :=
  (split2 [3, 3, 3, 2] stepChk
    pass_0
    pass_1)

/-! ## From the checks to the predicates -/

theorem ms5_length : ms5.length = 5 := rfl

theorem ms5_prod : listProd ms5 = 108 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 5 ms5 c) :
    c ∈ enumerateConfigs ms5 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms5_length]
  exact hc

theorem good5 : goodCycleForMs gc5 ms5 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt5 : DetExtendsCycle gc5 det5 := by
  intro t ht
  show det5 (gc5.movers.getD t 0)
      (GoodCycle.tripleAt gc5.n (gc5.configs.getD t []) (gc5.movers.getD t 0)) =
    (gc5.configs.getD ((t + 1) % gc5.configs.length) []).getD (gc5.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness5 : Liveness gc5.n ms5 det5 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood5 : MEAtGood gc5 det5 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure5 : Closure gc5 det5 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness5 : Fairness gc5 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc5 ms5 det5 y x) :
    rk5 y < rk5 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk5 x < k → Acc (BadStep gc5 ms5 det5) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk5 y < rk5 x := rank_step hyx
    omega

theorem convergence5 : Convergence gc5 ms5 det5 := by
  show WellFounded (BadStep gc5 ms5 det5)
  exact WellFounded.intro (fun x => acc_of_rank (rk5 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange5 : RuleInRange gc5.n ms5 det5 := by
  intro c hc i hi
  have hb : ∀ j, j < 5 → c.getD j 0 < ms5.getD j 0 := hc.2
  have hi' : i < 5 := hi
  have h1 : (i + 5 - 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 5 → ms5.getD j 0 ≤ 3 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 5 - 1) % 5) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms5.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 5) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 5 c i =
      [c.getD ((i + 5 - 1) % 5) 0, c.getD i 0, c.getD ((i + 1) % 5) 0] := rfl
  show det5 i (GoodCycle.tripleAt 5 c i) < ms5.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n5_valid : IsValidSelfStabilizingSystem gc5 ms5 det5 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good5, detExt5, liveness5, meAtGood5, closure5,
    fairness5, convergence5, ruleInRange5⟩

theorem hasValidSystem_ms5 : HasValidSystem ms5 := by
  unfold HasValidSystem
  exact ⟨gc5, det5, n5_valid⟩

/-- `M_5 ≤ 108`: some valid system on 5 sites has product 108. -/
theorem M5_le_108 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 108 :=
  ⟨ms5, ms5_length, hasValidSystem_ms5, ms5_prod⟩

#print axioms n5_valid
#print axioms M5_le_108

end StripCup2_5
end TokenRing
