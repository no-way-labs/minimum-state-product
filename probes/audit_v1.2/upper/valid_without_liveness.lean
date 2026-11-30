/-
  The predicate `LeanMn.valid` (lean/LeanMn/Dijkstra.lean) does not imply
  property (1) of the paper, liveness (every configuration has a privileged
  processor).  This file proves it by an example, `valid_without_liveness`.

  The system below is `w4optSystem` of lean/LeanMn/SmallN/Defs.lean (state
  vector (2,2,2,3), product 24) with two rule entries changed to "stay":
      P2 (0,0,1): 1 -> 0        P3 (0,1,0): 0 -> 1
  Neither entry is read on the good cycle.  After the change the configuration
  (0,0,0,1) (code 8) has no privileged processor.  Everything else, including
  the good cycle and the rank table, is copied from Defs.lean lines 232-416
  with the prefix `w4opt` renamed to `xw`.

  Run from the directory `lean/` of the repository, against the compiled
  library (this command builds nothing):

      lake env lean ../probes/audit_v1.2/upper/valid_without_liveness.lean

  The recorded output is `valid_without_liveness.out` in this directory.
-/
import LeanMn.Dijkstra

namespace LeanMn

def xwM (i : Fin 4) : Nat :=
  match i.val with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | _ => 3

def xwSpec : RingSpec where
  n := 4
  n_ge_4 := by omega
  m := xwM
  m_pos := by intro i; fin_cases i <;> simp [xwM]

def xwP0 (L S R : Nat) : Nat :=
  match L, S, R with
  | 0, 0, 0 => 1
  | 0, 0, 1 => 0
  | 0, 1, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 0 => 0
  | 1, 0, 1 => 1
  | 1, 1, 0 => 0
  | 1, 1, 1 => 1
  | 2, 0, 0 => 0
  | 2, 0, 1 => 0
  | 2, 1, 0 => 0
  | 2, 1, 1 => 0
  | _, _, _ => 0

def xwP1 (L S R : Nat) : Nat :=
  match L, S, R with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 0
  | 0, 1, 0 => 1
  | 0, 1, 1 => 0
  | 1, 0, 0 => 1
  | 1, 0, 1 => 0
  | 1, 1, 0 => 1
  | 1, 1, 1 => 1
  | _, _, _ => 0

def xwP2 (L S R : Nat) : Nat :=
  match L, S, R with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 0   -- CHANGED (w4optP2 has 1 here)
  | 0, 0, 2 => 0
  | 0, 1, 0 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => 0
  | 1, 0, 0 => 1
  | 1, 0, 1 => 0
  | 1, 0, 2 => 0
  | 1, 1, 0 => 1
  | 1, 1, 1 => 0
  | 1, 1, 2 => 0
  | _, _, _ => 0

def xwP3 (L S R : Nat) : Nat :=
  match L, S, R with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 0
  | 0, 1, 0 => 1   -- CHANGED (w4optP3 has 0 here)
  | 0, 1, 1 => 2
  | 0, 2, 0 => 0
  | 0, 2, 1 => 2
  | 1, 0, 0 => 0
  | 1, 0, 1 => 1
  | 1, 1, 0 => 2
  | 1, 1, 1 => 1
  | 1, 2, 0 => 2
  | 1, 2, 1 => 0
  | _, _, _ => 0

def xwTrans : TransFn xwSpec := fun i L S R =>
  let v := match i.val with
    | 0 => xwP0 L.val S.val R.val
    | 1 => xwP1 L.val S.val R.val
    | 2 => xwP2 L.val S.val R.val
    | 3 => xwP3 L.val S.val R.val
    | _ => 0
  ⟨v % xwSpec.m i, Nat.mod_lt _ (by fin_cases i <;> simp [xwSpec, xwM])⟩

def xwSystem : System := ⟨xwSpec, xwTrans⟩

theorem xw_stateProduct : stateProduct xwSpec = 24 := by
  simp [stateProduct, xwSpec, xwM, Fin.prod_univ_succ]

def xwCfg (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) : Config xwSpec
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3

def xwCfgCode (c : Config xwSpec) : Nat :=
  (c ⟨0, by decide⟩).1 + 2 * ((c ⟨1, by decide⟩).1 + 2 * ((c ⟨2, by decide⟩).1 + 2 * ((c ⟨3, by decide⟩).1)))

def xwCfgOfCode (k : Nat) : Config xwSpec :=
  xwCfg
    ⟨k % 2, by omega⟩
    ⟨(k / 2) % 2, by omega⟩
    ⟨(k / 4) % 2, by omega⟩
    ⟨(k / 8) % 3, by omega⟩

def xwGoodCycleCodes : List Nat := [0, 1, 3, 7, 15, 11, 19, 18, 2, 6, 4, 5, 13, 12, 20, 16]

def xwGoodCycleConfigs : List (Config xwSpec) :=
  xwGoodCycleCodes.map xwCfgOfCode

theorem xwGoodCycle_nonempty : xwGoodCycleConfigs ≠ [] := by
  simp [xwGoodCycleConfigs, xwGoodCycleCodes]

theorem xwGoodCycle_unique_privileged_aux :
    ∀ c ∈ xwGoodCycleConfigs,
      ∃ i, privileged xwSystem c i ∧
        ∀ j, privileged xwSystem c j → j = i := by
  native_decide

theorem xwGoodCycle_unique_privileged :
    ∀ c ∈ xwGoodCycleConfigs, ∃! i, privileged xwSystem c i := by
  intro c hc
  simpa [ExistsUnique] using xwGoodCycle_unique_privileged_aux c hc

theorem xwGoodCycle_closed :
    ∀ k : Fin xwGoodCycleConfigs.length,
      ∃ i,
        privileged xwSystem (xwGoodCycleConfigs.get k) i ∧
          xwGoodCycleConfigs.get (nextIndex xwGoodCycleConfigs k) =
            move xwSystem (xwGoodCycleConfigs.get k) i := by
  native_decide

theorem xwGoodCycle_distinct :
    ∀ j₁ j₂ : Fin xwGoodCycleConfigs.length,
      xwGoodCycleConfigs.get j₁ = xwGoodCycleConfigs.get j₂ → j₁ = j₂ := by
  native_decide

theorem xwGoodCycle_fair :
    ∀ i : Fin xwSystem.rs.n,
      ∃ k : Fin xwGoodCycleConfigs.length,
        ∃ j, privileged xwSystem (xwGoodCycleConfigs.get k) j ∧
          xwGoodCycleConfigs.get (nextIndex xwGoodCycleConfigs k) =
            move xwSystem (xwGoodCycleConfigs.get k) j ∧ j = i := by
  native_decide

def xwGoodCycle : GoodCycle xwSystem where
  configs := xwGoodCycleConfigs
  nonempty := xwGoodCycle_nonempty
  unique_privileged := xwGoodCycle_unique_privileged
  closed := xwGoodCycle_closed
  distinct := xwGoodCycle_distinct
  fair := xwGoodCycle_fair

def xwBadRank (c : Config xwSpec) : Nat :=
  match xwCfgCode c with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 2 | 15 => 0
  | 16 => 0 | 17 => 1 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 2 | 22 => 1 | 23 => 2
  | _ => 0

theorem xwBadRank_decreases (c c' : Config xwSpec)
    (hbad : c ∉ xwGoodCycleConfigs)
    (i : Fin xwSpec.n)
    (hpriv : privileged xwSystem c i)
    (hmove : c' = move xwSystem c i)
    (hnext : move xwSystem c i ∉ xwGoodCycleConfigs) :
    xwBadRank (move xwSystem c i) < xwBadRank c := by
  native_decide +revert

theorem xwBadRank_step :
    ∀ {c' c : Config xwSpec},
      badStep xwSystem xwGoodCycle c' c → xwBadRank c' < xwBadRank c := by
  intro c' c hstep
  rcases hstep with ⟨hbad, hnext, ⟨i, hpriv, rfl⟩⟩
  exact xwBadRank_decreases c _ hbad i hpriv rfl hnext

theorem xw_converges : converges xwSystem xwGoodCycle := by
  let f : Config xwSpec → Nat := xwBadRank
  let r : Config xwSpec → Config xwSpec → Prop := InvImage Nat.lt f
  have hwf : WellFounded r := by
    simpa [r] using (InvImage.wf f Nat.lt_wfRel.wf)
  refine Subrelation.wf (r := r) ?_ hwf
  intro c' c hstep
  exact xwBadRank_step hstep

theorem xw_valid : valid xwSystem := by
  exact ⟨xwGoodCycle, xw_converges⟩

/-- The configuration (0,0,0,1) has no privileged processor. -/
theorem xw_dead : ∀ i : Fin xwSystem.rs.n, ¬ privileged xwSystem (xwCfgOfCode 8) i := by
  native_decide

/-- `valid` does not imply liveness: a system that satisfies `valid`, on 4
    processors with product 24, in which some configuration is deadlocked. -/
theorem valid_without_liveness :
    ∃ sys : System, valid sys ∧ sys.rs.n = 4 ∧ stateProduct sys.rs = 24 ∧
      ∃ c : Config sys.rs, ∀ i : Fin sys.rs.n, ¬ privileged sys c i :=
  ⟨xwSystem, xw_valid, rfl, xw_stateProduct, xwCfgOfCode 8, xw_dead⟩

#print axioms valid_without_liveness
#eval (List.finRange 4).map (fun i => ((xwCfgOfCode 8) i).val)

end LeanMn
