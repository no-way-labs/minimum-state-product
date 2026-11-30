/-
  TokenRing.StripCup2_4

  A valid self-stabilizing system on `n = 4` sites.

  Alphabet sizes `ms4 = [2, 3, 3, 2]`, product 36 = 4 * 3 ^ 2.
  Good cycle of length 10.

  Main statements:
    * `n4_valid : IsValidSelfStabilizingSystem gc4 ms4 det4`
    * `M4_le_36 :
        ∃ ms, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 36`

  GENERATED FILE.  Data source: `witnesses/strip_cup2_n4.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace StripCup2_4, tag 4, small kernel, big kernel, prefix 0).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det4` is a total `DetFn 4` given by lookup in `tbl4`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      10 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 36 valid
      configurations (`enumerateConfigs ms4`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk4`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk4 y < rk4 x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `decide +kernel`; the pass
      over all configurations uses `decide +kernel`.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace StripCup2_4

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

/-- Alphabet sizes; the product is 36. -/
def ms4 : List Nat := [2, 3, 3, 2]

/-- The 10 configurations of the good cycle, in cycle order. -/
def cyc4 : List (List Nat) := [
  [0, 0, 0, 0],
  [1, 0, 0, 0],
  [1, 1, 0, 0],
  [1, 1, 1, 0],
  [1, 1, 1, 1],
  [1, 1, 2, 1],
  [1, 2, 2, 1],
  [0, 2, 2, 1],
  [0, 0, 2, 1],
  [0, 0, 0, 1]
]

/-- `mov4[t]` is the site that moves between `cyc4[t]` and `cyc4[t + 1]`. -/
def mov4 : List Nat :=
  [0, 1, 2, 3, 2, 1, 0, 1, 2, 3]

/-- The good cycle. -/
def gc4 : GoodCycle := { configs := cyc4, movers := mov4, n := 4 }

/-- Rule table: `tbl4[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 4).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl4 : List (List (List (List Nat))) := [
  -- site 0: a < 2, x < 2, b < 3
  [[[1, 1, 0], [1, 1, 1]],
   [[0, 1, 0], [0, 1, 0]]],
  -- site 1: a < 2, x < 3, b < 3
  [[[0, 0, 0], [0, 1, 0], [0, 2, 0]],
   [[1, 1, 1], [1, 1, 2], [0, 1, 2]]],
  -- site 2: a < 3, x < 3, b < 2
  [[[0, 0], [0, 0], [0, 0]],
   [[1, 1], [1, 2], [0, 2]],
   [[0, 2], [0, 2], [2, 2]]],
  -- site 3: a < 3, x < 2, b < 2
  [[[0, 0], [0, 0]],
   [[0, 1], [1, 1]],
   [[1, 1], [1, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det4 : DetFn 4 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl4.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 6

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `5` minus the length of the longest path that starts there
    and stays off the cycle; `5` is the maximum of these lengths. -/
def rkTbl : List (List (List (List Nat))) :=
  [[[[6, 6], [1, 5], [1, 6]], [[4, 3], [5, 4], [0, 5]], [[5, 4], [4, 5], [0, 6]]], [[[6, 4], [2, 3], [2, 3]], [[6, 5], [6, 6], [4, 6]], [[5, 3], [3, 4], [5, 6]]]]

/-- Rank of a configuration. -/
def rk4 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2, a3] =>
    (((rkTbl.getD a0 []).getD a1 []).getD a2 []).getD a3 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc4.WellFormed = true := by small_check

theorem good_ok :
    gc4.configs.all (fun c =>
      (List.range 4).all (fun i => decide (c.getD i 0 < ms4.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc4.configs.length).all (fun t =>
      decide (det4 (gc4.movers.getD t 0)
          (GoodCycle.tripleAt gc4.n (gc4.configs.getD t []) (gc4.movers.getD t 0)) =
        (gc4.configs.getD ((t + 1) % gc4.configs.length) []).getD
          (gc4.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc4.configs.all (fun c =>
      decide ((privilegedSites gc4.n det4 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc4.configs.length).all (fun t =>
      decide (applyDet gc4.n det4 (gc4.configs.getD t []) (gc4.movers.getD t 0) ∈
        gc4.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc4.n).all (fun i => decide (i ∈ gc4.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 4).all (fun j => decide (ms4.getD j 0 ≤ 3)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 4).all (fun i => (List.range 3).all (fun a =>
      (List.range (ms4.getD i 0)).all (fun x => (List.range 3).all (fun b =>
        decide (det4 i [a, x, b] < ms4.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 4 det4 c ≠ [] ∧
    ((rk4 c = rkBig ∧ c ∈ cyc4) ∨
      (privilegedSites 4 det4 c).all
        (fun i => decide (rk4 c < rk4 (applyDet 4 det4 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 4 det4 c ≠ [] ∧
    ((rk4 c = rkBig ∧ c ∈ cyc4) ∨
      (privilegedSites 4 det4 c).all
        (fun i => decide (rk4 c < rk4 (applyDet 4 det4 c i))) = true) := by
  unfold stepChk at h
  exact of_decide_eq_true h

theorem pass_ok : (enumerateConfigs ms4).all stepChk = true := by big_check

/-! ## From the checks to the predicates -/

theorem ms4_length : ms4.length = 4 := rfl

theorem ms4_prod : listProd ms4 = 36 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 4 ms4 c) :
    c ∈ enumerateConfigs ms4 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms4_length]
  exact hc

theorem good4 : goodCycleForMs gc4 ms4 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt4 : DetExtendsCycle gc4 det4 := by
  intro t ht
  show det4 (gc4.movers.getD t 0)
      (GoodCycle.tripleAt gc4.n (gc4.configs.getD t []) (gc4.movers.getD t 0)) =
    (gc4.configs.getD ((t + 1) % gc4.configs.length) []).getD (gc4.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness4 : Liveness gc4.n ms4 det4 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood4 : MEAtGood gc4 det4 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure4 : Closure gc4 det4 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness4 : Fairness gc4 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc4 ms4 det4 y x) :
    rk4 y < rk4 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk4 x < k → Acc (BadStep gc4 ms4 det4) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk4 y < rk4 x := rank_step hyx
    omega

theorem convergence4 : Convergence gc4 ms4 det4 := by
  show WellFounded (BadStep gc4 ms4 det4)
  exact WellFounded.intro (fun x => acc_of_rank (rk4 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange4 : RuleInRange gc4.n ms4 det4 := by
  intro c hc i hi
  have hb : ∀ j, j < 4 → c.getD j 0 < ms4.getD j 0 := hc.2
  have hi' : i < 4 := hi
  have h1 : (i + 4 - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 4 → ms4.getD j 0 ≤ 3 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 4 - 1) % 4) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms4.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 4) 0 < 3 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 4 c i =
      [c.getD ((i + 4 - 1) % 4) 0, c.getD i 0, c.getD ((i + 1) % 4) 0] := rfl
  show det4 i (GoodCycle.tripleAt 4 c i) < ms4.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n4_valid : IsValidSelfStabilizingSystem gc4 ms4 det4 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good4, detExt4, liveness4, meAtGood4, closure4,
    fairness4, convergence4, ruleInRange4⟩

theorem hasValidSystem_ms4 : HasValidSystem ms4 := by
  unfold HasValidSystem
  exact ⟨gc4, det4, n4_valid⟩

/-- `M_4 ≤ 36`: some valid system on 4 sites has product 36. -/
theorem M4_le_36 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 36 :=
  ⟨ms4, ms4_length, hasValidSystem_ms4, ms4_prod⟩

#print axioms n4_valid
#print axioms M4_le_36

end StripCup2_4
end TokenRing
