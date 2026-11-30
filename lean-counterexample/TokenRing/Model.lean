/-
  TokenRing.Model

  The model of a self-stabilizing token ring and the predicate "valid
  self-stabilizing system", stated for an arbitrary per-site rule.

  A ring has `n` sites.  Site `i` holds a value below `ms[i]`.  A rule
  `det : DetFn n` gives the new value of site `i` from the triple
  `[c[i-1], c[i], c[i+1]]` (indices mod `n`).  Site `i` is privileged at a
  configuration `c` when the rule changes its value there.  A central daemon
  fires one privileged site at a time.

  `IsValidSelfStabilizingSystem gc ms det` says that the rule `det` on the
  alphabet sizes `ms` is self-stabilizing with good cycle `gc`.
  `ClaimedLowerBound` is the lower bound on `listProd ms` claimed in paper2
  for `n ≥ 9`; `N9Counterexample.lean` and `N10Counterexample.lean` refute it.

  The definitions have the same meaning as the ones in `paper7_dev_010`
  (`Paper7Verifier.GOrb`, `Protocol`, `LowerBound`, `UniversalProtocol`,
  `BasinGapPigeonhole`).  This file has no imports.
-/

namespace TokenRing

/-! ## Cycles -/

/-- A cycle of configurations.  `configs` lists the configurations in cycle
    order, `movers[t]` is the site that changes between `configs[t]` and
    `configs[(t + 1) % L]`, and `n` is the number of sites.  The structure
    carries no invariants; `GoodCycle.WellFormed` states them. -/
structure GoodCycle where
  configs : List (List Nat)
  movers  : List Nat
  n       : Nat
deriving DecidableEq, Repr

namespace GoodCycle

/-- Local triple at site `a` in configuration `c`:
    `[c[a-1 mod n], c[a], c[a+1 mod n]]`. -/
def tripleAt (n : Nat) (c : List Nat) (a : Nat) : List Nat :=
  if n = 0 then []
  else
    let am1 := (a + n - 1) % n
    let ap1 := (a + 1) % n
    [c.getD am1 0, c.getD a 0, c.getD ap1 0]

/-- The sites below `n` at which two configurations differ. -/
def diffSites (n : Nat) (c c' : List Nat) : List Nat :=
  (List.range n).filter (fun i => decide (c.getD i 0 ≠ c'.getD i 0))

/-- Structural invariants of a cycle: it is nonempty, `n > 0`, there is one
    mover per configuration, every configuration has length `n`, and for each
    step `t` the mover `movers[t]` is below `n` and is the only site at which
    `configs[t]` and `configs[(t + 1) % L]` differ. -/
def WellFormed (gc : GoodCycle) : Bool :=
  decide (gc.configs.length > 0) &&
  decide (gc.n > 0) &&
  decide (gc.movers.length = gc.configs.length) &&
  gc.configs.all (fun c => decide (c.length = gc.n)) &&
  (List.range gc.configs.length).all (fun t =>
    let L := gc.configs.length
    let c_t := gc.configs.getD t []
    let c_next := gc.configs.getD ((t + 1) % L) []
    let m_t := gc.movers.getD t 0
    decide (m_t < gc.n) &&
    decide (diffSites gc.n c_t c_next = [m_t]))

end GoodCycle

/-! ## Rules and configurations -/

/-- A rule: from the site index and the local triple `[c[i-1], c[i], c[i+1]]`
    it gives the new value of site `i`.  The function is total; the validity
    predicate constrains it only on triples of valid configurations. -/
def DetFn (_n : Nat) := Nat → List Nat → Nat

/-- Fire site `i`: replace `c[i]` by `det i (tripleAt n c i)`.  For `i ≥ n`
    the configuration is unchanged. -/
def applyDet (n : Nat) (det : DetFn n) (c : List Nat) (i : Nat) : List Nat :=
  if i < n then
    c.set i (det i (GoodCycle.tripleAt n c i))
  else c

/-- `c` is a configuration for the alphabet sizes `ms`: it has length `n` and
    every site value is below its bound. -/
def IsValidConfig (n : Nat) (ms : List Nat) (c : List Nat) : Prop :=
  c.length = n ∧ ∀ i, i < n → c.getD i 0 < ms.getD i 0

/-- The rule agrees with the cycle: at step `t` it maps the triple of the
    mover in `configs[t]` to the mover's value in the next configuration. -/
def DetExtendsCycle (gc : GoodCycle) (det : DetFn gc.n) : Prop :=
  ∀ t : Nat, t < gc.configs.length →
    let m := gc.movers.getD t 0
    let c_t := gc.configs.getD t []
    let c_next := gc.configs.getD ((t + 1) % gc.configs.length) []
    det m (GoodCycle.tripleAt gc.n c_t m) = c_next.getD m 0

/-- The cycle fits the alphabet sizes: `gc.n = ms.length` and every cycle
    configuration respects the bounds. -/
def goodCycleForMs (gc : GoodCycle) (ms : List Nat) : Prop :=
  gc.n = ms.length ∧
  ∀ c ∈ gc.configs, ∀ i : Nat, i < gc.n → c.getD i 0 < ms.getD i 0

/-! ## Privileged sites -/

/-- Site `i` is privileged at `c` under `det`: firing it changes its value. -/
def isPrivileged (n : Nat) (det : DetFn n) (c : List Nat) (i : Nat) : Prop :=
  det i (GoodCycle.tripleAt n c i) ≠ c.getD i 0

/-- Bool version of `isPrivileged`. -/
def isPrivilegedBool (n : Nat) (det : DetFn n) (c : List Nat) (i : Nat) : Bool :=
  decide (det i (GoodCycle.tripleAt n c i) ≠ c.getD i 0)

/-- The privileged sites of `c` under `det`, among the sites below `n`. -/
def privilegedSites (n : Nat) (det : DetFn n) (c : List Nat) : List Nat :=
  (List.range n).filter (fun i => isPrivilegedBool n det c i)

/-! ## The properties of a valid system -/

/-- Liveness: every valid configuration has a privileged site. -/
def Liveness (n : Nat) (ms : List Nat) (det : DetFn n) : Prop :=
  ∀ c : List Nat, IsValidConfig n ms c → privilegedSites n det c ≠ []

/-- Mutual exclusion on the cycle: every cycle configuration has exactly one
    privileged site. -/
def MEAtGood (gc : GoodCycle) (det : DetFn gc.n) : Prop :=
  ∀ c ∈ gc.configs, (privilegedSites gc.n det c).length = 1

/-- Closure: firing the recorded mover at a cycle configuration gives a cycle
    configuration. -/
def Closure (gc : GoodCycle) (det : DetFn gc.n) : Prop :=
  ∀ t : Nat, t < gc.configs.length →
    applyDet gc.n det (gc.configs.getD t []) (gc.movers.getD t 0) ∈ gc.configs

/-- Fairness: every site moves somewhere on the cycle. -/
def Fairness (gc : GoodCycle) : Prop :=
  ∀ i : Nat, i < gc.n → i ∈ gc.movers

/-- One step of the central daemon: from a valid configuration `c`, fire some
    privileged site and reach the valid configuration `c'`. -/
def NondetStep
    (n : Nat) (ms : List Nat) (det : DetFn n) (c c' : List Nat) : Prop :=
  IsValidConfig n ms c ∧
  ∃ i : Nat, i ∈ privilegedSites n det c ∧
    c' = applyDet n det c i ∧ IsValidConfig n ms c'

/-- A daemon step between two configurations that are both off the cycle. -/
def BadStep
    (gc : GoodCycle) (ms : List Nat) (det : DetFn gc.n)
    (c c' : List Nat) : Prop :=
  c ∉ gc.configs ∧ c' ∉ gc.configs ∧ NondetStep gc.n ms det c c'

/-- Convergence: no execution stays off the cycle forever.  `BadStep c c'`
    means that `c` moves to `c'`, so well-foundedness rules out infinite chains
    `... → c₂ → c₁ → c₀` of steps off the cycle; on the finite set of valid
    configurations this is the same as having no cycle off `gc`. -/
def Convergence (gc : GoodCycle) (ms : List Nat) (det : DetFn gc.n) : Prop :=
  WellFounded (BadStep gc ms det)

/-- The rule keeps every site inside its alphabet on triples of valid
    configurations. -/
def RuleInRange (n : Nat) (ms : List Nat) (det : DetFn n) : Prop :=
  ∀ c : List Nat, IsValidConfig n ms c →
    ∀ i : Nat, i < n → det i (GoodCycle.tripleAt n c i) < ms.getD i 0

/-- The rule `det` on the alphabet sizes `ms` is a valid self-stabilizing
    system with good cycle `gc`. -/
def IsValidSelfStabilizingSystem
    (gc : GoodCycle) (ms : List Nat) (det : DetFn gc.n) : Prop :=
  gc.WellFormed = true ∧
  goodCycleForMs gc ms ∧
  DetExtendsCycle gc det ∧
  Liveness gc.n ms det ∧
  MEAtGood gc det ∧
  Closure gc det ∧
  Fairness gc ∧
  Convergence gc ms det ∧
  RuleInRange gc.n ms det

/-! ## The lower bound claimed in paper2 -/

/-- Product of a list of alphabet sizes. -/
def listProd (xs : List Nat) : Nat := xs.foldl (· * ·) 1

/-- The alphabet sizes `ms` admit a valid system: some cycle and some rule
    form one.  The number of sites is tied to `ms` inside the predicate
    (`goodCycleForMs` contains `gc.n = ms.length`). -/
def HasValidSystem (ms : List Nat) : Prop :=
  ∃ (gc : GoodCycle) (det : DetFn gc.n), IsValidSelfStabilizingSystem gc ms det

/-- The lower bound claimed in paper2 (Conjecture C there): for `n ≥ 9`, every
    list of `n` alphabet sizes that admits a valid system has product at least
    `4 * 3 ^ (n - 2)`.  It is false; see `N9Counterexample.lean` and
    `N10Counterexample.lean`. -/
def ClaimedLowerBound : Prop :=
  ∀ (n : Nat), n ≥ 9 →
    ∀ (ms : List Nat), ms.length = n →
      HasValidSystem ms →
      listProd ms ≥ 4 * 3 ^ (n - 2)

/-- `ClaimedLowerBound` with `HasValidSystem` unfolded. -/
theorem claimedLowerBound_iff :
    ClaimedLowerBound ↔
      ∀ (n : Nat), n ≥ 9 →
        ∀ (ms : List Nat), ms.length = n →
          (∃ (gc : GoodCycle) (det : DetFn gc.n),
              IsValidSelfStabilizingSystem gc ms det) →
          listProd ms ≥ 4 * 3 ^ (n - 2) :=
  Iff.rfl

/-! ## Enumeration of the configurations -/

/-- All configurations for the alphabet sizes `ms`: the lists
    `[v_0, ..., v_{n-1}]` with `v_i < ms[i]`. -/
def enumerateConfigs : List Nat → List (List Nat)
  | [] => [[]]
  | mi :: rest =>
    let tails := enumerateConfigs rest
    (List.range mi).flatMap (fun v => tails.map (fun t => v :: t))

/-- The enumeration is complete. -/
theorem mem_enumerateConfigs (ms c : List Nat) (hlen : c.length = ms.length)
    (hb : ∀ i, i < ms.length → c.getD i 0 < ms.getD i 0) :
    c ∈ enumerateConfigs ms := by
  induction ms generalizing c with
  | nil =>
    have hc : c = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hc]
    simp [enumerateConfigs]
  | cons mi rest ih =>
    cases c with
    | nil =>
      have h : 0 = rest.length + 1 := hlen
      -- Not `omega`: it would prove the goal `[] ∈ enumerateConfigs _` by
      -- contradiction through a `Decidable` instance, and on Lean 4.36 the
      -- `LawfulBEq Nat` proof in that instance depends on `Classical.choice`.
      exact absurd h.symm (Nat.succ_ne_zero _)
    | cons head tail =>
      have h0 : head < mi := hb 0 (Nat.succ_pos _)
      have htl : tail.length = rest.length := by
        have h : tail.length + 1 = rest.length + 1 := hlen
        omega
      have hbt : ∀ i, i < rest.length → tail.getD i 0 < rest.getD i 0 :=
        fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)
      simp only [enumerateConfigs]
      rw [List.mem_flatMap]
      refine ⟨head, List.mem_range.mpr h0, ?_⟩
      rw [List.mem_map]
      exact ⟨tail, ih tail htl hbt, rfl⟩

/-- Every valid configuration occurs in the enumeration. -/
theorem mem_enumerateConfigs_of_valid {ms c : List Nat}
    (h : IsValidConfig ms.length ms c) : c ∈ enumerateConfigs ms :=
  mem_enumerateConfigs ms c h.1 h.2

/-- Split the enumeration on the value of the first site: a Bool predicate
    holds on all configurations for `m :: rest` if, for every `v < m`, it holds
    on `v :: t` for all configurations `t` for `rest`. -/
theorem enumerateConfigs_all_cons (m : Nat) (rest : List Nat) (p : List Nat → Bool)
    (h : ∀ v, v < m → (enumerateConfigs rest).all (fun t => p (v :: t)) = true) :
    (enumerateConfigs (m :: rest)).all p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  simp only [enumerateConfigs] at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨v, hv, hc_in⟩ := hc
  rw [List.mem_map] at hc_in
  obtain ⟨t, ht, hc_eq⟩ := hc_in
  rw [← hc_eq]
  exact List.all_eq_true.mp (h v (List.mem_range.mp hv)) t ht

end TokenRing
