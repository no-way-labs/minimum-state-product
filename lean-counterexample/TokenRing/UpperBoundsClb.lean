/-
  TokenRing.UpperBoundsClb

  The statements `strip_5`, ..., `strip_10` of `TokenRing/UpperBounds.lean` a
  second time, proved from the CLB rule on the ternary strip
  `[2, 3, ..., 3, 2]`:

      ∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (n - 2)

  The theorems are `strip_clb_5`, ..., `strip_clb_10`, in the namespace
  `TokenRing.UpperBounds`.  They are in a module of their own, so that
  `UpperBounds.lean` imports one witness module for each of its statements.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Do not edit by hand; change the generator and run it again.
-/

import TokenRing.StripClb5
import TokenRing.StripClb6
import TokenRing.StripClb7
import TokenRing.StripClb8
import TokenRing.StripClb9
import TokenRing.StripClb10

-- Check this file on one thread, like the witness modules.
set_option Elab.async false

namespace TokenRing
namespace UpperBounds

/-! ## The CLB rule on the ternary strip `[2, 3, ..., 3, 2]` -/

/-- `n = 5`: the CLB rule on `[2, 3, 3, 3, 2]`, product 108 = 4 * 3 ^ 3 (`TokenRing.StripClb5`). -/
theorem strip_clb_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (5 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb5.M5_le_108
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 6`: the CLB rule on `[2, 3, 3, 3, 3, 2]`, product 324 = 4 * 3 ^ 4 (`TokenRing.StripClb6`). -/
theorem strip_clb_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (6 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb6.M6_le_324
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 7`: the CLB rule on `[2, 3, 3, 3, 3, 3, 2]`, product 972 = 4 * 3 ^ 5 (`TokenRing.StripClb7`). -/
theorem strip_clb_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (7 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb7.M7_le_972
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 8`: the CLB rule on `[2, 3, 3, 3, 3, 3, 3, 2]`, product 2916 = 4 * 3 ^ 6 (`TokenRing.StripClb8`). -/
theorem strip_clb_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (8 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb8.M8_le_2916
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 9`: the CLB rule on `[2, 3, 3, 3, 3, 3, 3, 3, 2]`, product 8748 = 4 * 3 ^ 7 (`TokenRing.StripClb9`). -/
theorem strip_clb_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (9 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb9.M9_le_8748
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

/-- `n = 10`: the CLB rule on `[2, 3, 3, 3, 3, 3, 3, 3, 3, 2]`, product 26244 = 4 * 3 ^ 8 (`TokenRing.StripClb10`). -/
theorem strip_clb_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (10 - 2) := by
  obtain ⟨ms, hlen, hvalid, hprod⟩ := StripClb10.M10_le_26244
  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩

#print axioms strip_clb_5
#print axioms strip_clb_6
#print axioms strip_clb_7
#print axioms strip_clb_8
#print axioms strip_clb_9
#print axioms strip_clb_10

end UpperBounds
end TokenRing
