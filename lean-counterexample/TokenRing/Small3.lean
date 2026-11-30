/-
  TokenRing.Small3

  A valid self-stabilizing system on `n = 3` sites.

  Alphabet sizes `ms3 = [2, 2, 2]`, product 8.
  Good cycle of length 6.

  Main statements:
    * `n3_valid : IsValidSelfStabilizingSystem gc3 ms3 det3`
    * `M3_le_8 :
        ∃ ms, ms.length = 3 ∧ HasValidSystem ms ∧ listProd ms = 8`

  GENERATED FILE.  Data source: `witnesses/witness_n3_p8.json`.
  Generator: `satlab/gen_lean_counterexample.py` (namespace Small3, tag 3, small kernel, big kernel, prefix 0).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det3` is a total `DetFn 3` given by lookup in `tbl3`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      6 cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all 8 valid
      configurations (`enumerateConfigs ms3`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk3`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk3 y < rk3 x`, and `Acc` follows by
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
namespace Small3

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

/-- Alphabet sizes; the product is 8. -/
def ms3 : List Nat := [2, 2, 2]

/-- The 6 configurations of the good cycle, in cycle order. -/
def cyc3 : List (List Nat) := [
  [0, 0, 0],
  [1, 0, 0],
  [1, 0, 1],
  [0, 0, 1],
  [0, 1, 1],
  [0, 1, 0]
]

/-- `mov3[t]` is the site that moves between `cyc3[t]` and `cyc3[t + 1]`. -/
def mov3 : List Nat :=
  [0, 2, 0, 1, 2, 1]

/-- The good cycle. -/
def gc3 : GoodCycle := { configs := cyc3, movers := mov3, n := 3 }

/-- Rule table: `tbl3[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod 3).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl3 : List (List (List (List Nat))) := [
  -- site 0: a < 2, x < 2, b < 2
  [[[1, 0], [1, 0]],
   [[0, 0], [0, 1]]],
  -- site 1: a < 2, x < 2, b < 2
  [[[0, 1], [0, 1]],
   [[0, 0], [1, 0]]],
  -- site 2: a < 2, x < 2, b < 2
  [[[0, 1], [1, 1]],
   [[0, 0], [0, 1]]]
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det3 : DetFn 3 := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl3.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := 1

/-- Rank table, indexed by the site values.  For a configuration off the cycle
    the entry is `0` minus the length of the longest path that starts there
    and stays off the cycle; `0` is the maximum of these lengths. -/
def rkTbl : List (List (List Nat)) :=
  [[[1, 1], [1, 1]], [[1, 1], [0, 0]]]

/-- Rank of a configuration. -/
def rk3 (c : List Nat) : Nat :=
  match c with
  | [a0, a1, a2] =>
    ((rkTbl.getD a0 []).getD a1 []).getD a2 0
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc3.WellFormed = true := by small_check

theorem good_ok :
    gc3.configs.all (fun c =>
      (List.range 3).all (fun i => decide (c.getD i 0 < ms3.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc3.configs.length).all (fun t =>
      decide (det3 (gc3.movers.getD t 0)
          (GoodCycle.tripleAt gc3.n (gc3.configs.getD t []) (gc3.movers.getD t 0)) =
        (gc3.configs.getD ((t + 1) % gc3.configs.length) []).getD
          (gc3.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc3.configs.all (fun c =>
      decide ((privilegedSites gc3.n det3 c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc3.configs.length).all (fun t =>
      decide (applyDet gc3.n det3 (gc3.configs.getD t []) (gc3.movers.getD t 0) ∈
        gc3.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc3.n).all (fun i => decide (i ∈ gc3.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range 3).all (fun j => decide (ms3.getD j 0 ≤ 2)) = true := by
  small_check

theorem tblRange_ok :
    (List.range 3).all (fun i => (List.range 2).all (fun a =>
      (List.range (ms3.getD i 0)).all (fun x => (List.range 2).all (fun b =>
        decide (det3 i [a, x, b] < ms3.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites 3 det3 c ≠ [] ∧
    ((rk3 c = rkBig ∧ c ∈ cyc3) ∨
      (privilegedSites 3 det3 c).all
        (fun i => decide (rk3 c < rk3 (applyDet 3 det3 c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites 3 det3 c ≠ [] ∧
    ((rk3 c = rkBig ∧ c ∈ cyc3) ∨
      (privilegedSites 3 det3 c).all
        (fun i => decide (rk3 c < rk3 (applyDet 3 det3 c i))) = true) := by
  unfold stepChk at h
  exact of_decide_eq_true h

theorem pass_ok : (enumerateConfigs ms3).all stepChk = true := by big_check

/-! ## From the checks to the predicates -/

theorem ms3_length : ms3.length = 3 := rfl

theorem ms3_prod : listProd ms3 = 8 := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig 3 ms3 c) :
    c ∈ enumerateConfigs ms3 := by
  apply mem_enumerateConfigs_of_valid
  rw [ms3_length]
  exact hc

theorem good3 : goodCycleForMs gc3 ms3 := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt3 : DetExtendsCycle gc3 det3 := by
  intro t ht
  show det3 (gc3.movers.getD t 0)
      (GoodCycle.tripleAt gc3.n (gc3.configs.getD t []) (gc3.movers.getD t 0)) =
    (gc3.configs.getD ((t + 1) % gc3.configs.length) []).getD (gc3.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness3 : Liveness gc3.n ms3 det3 := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood3 : MEAtGood gc3 det3 := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure3 : Closure gc3 det3 := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness3 : Fairness gc3 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc3 ms3 det3 y x) :
    rk3 y < rk3 x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk3 x < k → Acc (BadStep gc3 ms3 det3) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk3 y < rk3 x := rank_step hyx
    omega

theorem convergence3 : Convergence gc3 ms3 det3 := by
  show WellFounded (BadStep gc3 ms3 det3)
  exact WellFounded.intro (fun x => acc_of_rank (rk3 x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange3 : RuleInRange gc3.n ms3 det3 := by
  intro c hc i hi
  have hb : ∀ j, j < 3 → c.getD j 0 < ms3.getD j 0 := hc.2
  have hi' : i < 3 := hi
  have h1 : (i + 3 - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < 3 → ms3.getD j 0 ≤ 2 := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + 3 - 1) % 3) 0 < 2 :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms3.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % 3) 0 < 2 :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt 3 c i =
      [c.getD ((i + 3 - 1) % 3) 0, c.getD i 0, c.getD ((i + 1) % 3) 0] := rfl
  show det3 i (GoodCycle.tripleAt 3 c i) < ms3.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## The system -/

/-- The witness is a valid self-stabilizing system. -/
theorem n3_valid : IsValidSelfStabilizingSystem gc3 ms3 det3 := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good3, detExt3, liveness3, meAtGood3, closure3,
    fairness3, convergence3, ruleInRange3⟩

theorem hasValidSystem_ms3 : HasValidSystem ms3 := by
  unfold HasValidSystem
  exact ⟨gc3, det3, n3_valid⟩

/-- `M_3 ≤ 8`: some valid system on 3 sites has product 8. -/
theorem M3_le_8 :
    ∃ ms : List Nat, ms.length = 3 ∧ HasValidSystem ms ∧ listProd ms = 8 :=
  ⟨ms3, ms3_length, hasValidSystem_ms3, ms3_prod⟩

#print axioms n3_valid
#print axioms M3_le_8

end Small3
end TokenRing
