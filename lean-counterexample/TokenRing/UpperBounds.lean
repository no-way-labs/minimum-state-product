/-
  TokenRing.UpperBounds

  The valid systems of this project, collected as existence statements.  Each
  statement fixes the number of sites `n` and the product `P`:

      ∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = P

  `HasValidSystem ms` is `∃ gc det, IsValidSelfStabilizingSystem gc ms det`
  (`TokenRing/Model.lean`).  That predicate contains `gc.n = ms.length`, so the
  system has `n` sites, and it contains `Liveness`.

    * `upper_bound_3`, ..., `upper_bound_10`: for each `n` the least product
      among the systems of this project (8, 24, 96, 288, 864, 2592, 7776,
      23328).  `upper_bounds` is their conjunction.
    * `strip_4`, ..., `strip_10`: the product `4 * 3 ^ (n - 2)`, from the CUP-2
      rule on the ternary strip `[2, 3, ..., 3, 2]`.  `strip_all` states them
      for all `n` with `4 ≤ n ≤ 10`; `strip_sizes_4`, ..., `strip_sizes_10`
      name the alphabet sizes.
    * `n4_product_32`: the system on `[2, 2, 2, 4]`.

  `TokenRing/UpperBoundsClb.lean` proves the statements `strip_5`, ...,
  `strip_10` a second time, from the CLB rule on the same alphabet sizes.

  Not formalised: the least product over all valid systems on `n` sites (M_n)
  and every lower bound on it.  A theorem here says that a valid system with
  the stated number of sites and product exists.  Each one is proved from the
  existence theorem of the imported module named in its comment.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Do not edit by hand; change the generator and run it again.
-/

import TokenRing.Small3
import TokenRing.Small4
import TokenRing.Small4P32
import TokenRing.Absorber5
import TokenRing.Absorber6
import TokenRing.Absorber7
import TokenRing.Absorber8
import TokenRing.StripCup2_4
import TokenRing.StripCup2_5
import TokenRing.StripCup2_6
import TokenRing.StripCup2_7
import TokenRing.StripCup2_8
import TokenRing.StripCup2_9
import TokenRing.StripCup2_10
import TokenRing.N9Counterexample
import TokenRing.N10Counterexample

-- Check this file on one thread, like the witness modules.
set_option Elab.async false

namespace TokenRing
namespace UpperBounds

/-! ## For each number of sites, the least product among the systems here -/

/-- `n = 3`: alphabet sizes `[2, 2, 2]`, product 8 (`TokenRing.Small3`). -/
theorem upper_bound_3 :
    ∃ ms : List Nat, ms.length = 3 ∧ HasValidSystem ms ∧ listProd ms = 8 :=
  Small3.M3_le_8

/-- `n = 4`: alphabet sizes `[2, 2, 2, 3]`, product 24 (`TokenRing.Small4`). -/
theorem upper_bound_4 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 24 :=
  Small4.M4_le_24

/-- `n = 5`: alphabet sizes `[2, 2, 2, 3, 4]`, product 96 (`TokenRing.Absorber5`). -/
theorem upper_bound_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 96 :=
  Absorber5.M5_le_96

/-- `n = 6`: alphabet sizes `[2, 2, 2, 4, 3, 3]`, product 288 (`TokenRing.Absorber6`). -/
theorem upper_bound_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 288 :=
  Absorber6.M6_le_288

/-- `n = 7`: alphabet sizes `[3, 2, 2, 2, 3, 4, 3]`, product 864 (`TokenRing.Absorber7`). -/
theorem upper_bound_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 864 :=
  Absorber7.M7_le_864

/-- `n = 8`: alphabet sizes `[2, 2, 3, 4, 3, 3, 2, 3]`, product 2592 (`TokenRing.Absorber8`). -/
theorem upper_bound_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2592 :=
  Absorber8.M8_le_2592

/-- `n = 9`: alphabet sizes `[2, 2, 3, 4, 3, 3, 3, 3, 2]`, product 7776 (`TokenRing.N9Counterexample`). -/
theorem upper_bound_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 7776 :=
  N9.M9_le_7776

/-- `n = 10`: alphabet sizes `[2, 2, 3, 4, 3, 3, 3, 3, 3, 2]`, product 23328 (`TokenRing.N10Counterexample`). -/
theorem upper_bound_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 23328 :=
  N10.M10_le_23328

/-- The statements `upper_bound_3`, ..., `upper_bound_10` together. -/
theorem upper_bounds :
    (∃ ms : List Nat, ms.length = 3 ∧ HasValidSystem ms ∧ listProd ms = 8) ∧
    (∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 24) ∧
    (∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 96) ∧
    (∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 288) ∧
    (∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 864) ∧
    (∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2592) ∧
    (∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 7776) ∧
    (∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 23328) :=
  ⟨upper_bound_3, upper_bound_4, upper_bound_5, upper_bound_6,
    upper_bound_7, upper_bound_8, upper_bound_9, upper_bound_10⟩

/-! ## The ternary strip `[2, 3, ..., 3, 2]`: product `4 * 3 ^ (n - 2)` -/

/-- `n = 4`: the CUP-2 rule on `[2, 3, 3, 2]`, product 36 = 4 * 3 ^ 2 (`TokenRing.StripCup2_4`). -/
theorem strip_4 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (4 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_4.M4_le_36
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 5`: the CUP-2 rule on `[2, 3, 3, 3, 2]`, product 108 = 4 * 3 ^ 3 (`TokenRing.StripCup2_5`). -/
theorem strip_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (5 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_5.M5_le_108
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 6`: the CUP-2 rule on `[2, 3, 3, 3, 3, 2]`, product 324 = 4 * 3 ^ 4 (`TokenRing.StripCup2_6`). -/
theorem strip_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (6 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_6.M6_le_324
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 7`: the CUP-2 rule on `[2, 3, 3, 3, 3, 3, 2]`, product 972 = 4 * 3 ^ 5 (`TokenRing.StripCup2_7`). -/
theorem strip_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (7 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_7.M7_le_972
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 8`: the CUP-2 rule on `[2, 3, 3, 3, 3, 3, 3, 2]`, product 2916 = 4 * 3 ^ 6 (`TokenRing.StripCup2_8`). -/
theorem strip_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (8 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_8.M8_le_2916
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 9`: the CUP-2 rule on `[2, 3, 3, 3, 3, 3, 3, 3, 2]`, product 8748 = 4 * 3 ^ 7 (`TokenRing.StripCup2_9`). -/
theorem strip_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (9 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_9.M9_le_8748
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 10`: the CUP-2 rule on `[2, 3, 3, 3, 3, 3, 3, 3, 3, 2]`, product 26244 = 4 * 3 ^ 8 (`TokenRing.StripCup2_10`). -/
theorem strip_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (10 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripCup2_10.M10_le_26244
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- The statements `strip_4`, ..., `strip_10` as one statement about `n`. -/
theorem strip_all (n : Nat) (hlo : 4 ≤ n) (hhi : n ≤ 10) :
    ∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (n - 2) := by
  have h : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strip_4
  · exact strip_5
  · exact strip_6
  · exact strip_7
  · exact strip_8
  · exact strip_9
  · exact strip_10

/-- The alphabet sizes of the ternary strip on 4 sites admit a valid system (`TokenRing.StripCup2_4`). -/
theorem strip_sizes_4 :
    HasValidSystem [2, 3, 3, 2] :=
  StripCup2_4.hasValidSystem_ms4

/-- The alphabet sizes of the ternary strip on 5 sites admit a valid system (`TokenRing.StripCup2_5`). -/
theorem strip_sizes_5 :
    HasValidSystem [2, 3, 3, 3, 2] :=
  StripCup2_5.hasValidSystem_ms5

/-- The alphabet sizes of the ternary strip on 6 sites admit a valid system (`TokenRing.StripCup2_6`). -/
theorem strip_sizes_6 :
    HasValidSystem [2, 3, 3, 3, 3, 2] :=
  StripCup2_6.hasValidSystem_ms6

/-- The alphabet sizes of the ternary strip on 7 sites admit a valid system (`TokenRing.StripCup2_7`). -/
theorem strip_sizes_7 :
    HasValidSystem [2, 3, 3, 3, 3, 3, 2] :=
  StripCup2_7.hasValidSystem_ms7

/-- The alphabet sizes of the ternary strip on 8 sites admit a valid system (`TokenRing.StripCup2_8`). -/
theorem strip_sizes_8 :
    HasValidSystem [2, 3, 3, 3, 3, 3, 3, 2] :=
  StripCup2_8.hasValidSystem_ms8

/-- The alphabet sizes of the ternary strip on 9 sites admit a valid system (`TokenRing.StripCup2_9`). -/
theorem strip_sizes_9 :
    HasValidSystem [2, 3, 3, 3, 3, 3, 3, 3, 2] :=
  StripCup2_9.hasValidSystem_ms9

/-- The alphabet sizes of the ternary strip on 10 sites admit a valid system (`TokenRing.StripCup2_10`). -/
theorem strip_sizes_10 :
    HasValidSystem [2, 3, 3, 3, 3, 3, 3, 3, 3, 2] :=
  StripCup2_10.hasValidSystem_ms10

/-! ## A further system -/

/-- `n = 4`: alphabet sizes `[2, 2, 2, 4]`, product 32 (`TokenRing.Small4P32`). -/
theorem n4_product_32 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 32 :=
  Small4P32.M4_le_32

#print axioms upper_bound_3
#print axioms upper_bound_4
#print axioms upper_bound_5
#print axioms upper_bound_6
#print axioms upper_bound_7
#print axioms upper_bound_8
#print axioms upper_bound_9
#print axioms upper_bound_10
#print axioms upper_bounds
#print axioms strip_4
#print axioms strip_5
#print axioms strip_6
#print axioms strip_7
#print axioms strip_8
#print axioms strip_9
#print axioms strip_10
#print axioms strip_all
#print axioms strip_sizes_4
#print axioms strip_sizes_5
#print axioms strip_sizes_6
#print axioms strip_sizes_7
#print axioms strip_sizes_8
#print axioms strip_sizes_9
#print axioms strip_sizes_10
#print axioms n4_product_32

end UpperBounds
end TokenRing
