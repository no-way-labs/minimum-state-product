/-
  TokenRing.Challenge

  The statements that `lake comparator` judges, each with `sorry` for its
  proof.  This file imports `TokenRing.Model` and nothing else.  It holds no
  witness data and no proof.  The root module `TokenRing` does not import it,
  so `lake build` and `lake check` leave it out.

  `comparator.json` names this module as the challenge, the root module
  `TokenRing` as the solution, and the 23 theorems below.
  `lake comparator` accepts the solution if each of these theorems has in the
  solution the statement that it has here, depends on no axiom other than
  `propext` and `Quot.sound`, and is accepted by the kernel.  It also checks
  that every declaration used in a statement is the same on both sides.  Here
  these declarations are the definitions of `TokenRing/Model.lean`, which
  both sides import, and declarations of Lean's core library.

    * `UpperBounds.upper_bound_3`, ..., `UpperBounds.upper_bound_10`: some
      valid system on `n` sites has the stated product.
    * `UpperBounds.strip_4`, ..., `UpperBounds.strip_10`: some valid system
      on `n` sites has product `4 * 3 ^ (n - 2)`.
    * `UpperBounds.strip_clb_5`, ..., `UpperBounds.strip_clb_10`: the
      statements of `strip_5`, ..., `strip_10` again.  The solution proves
      them from a second rule.
    * `N9.claimedLowerBound_false`, `N10.claimedLowerBound_false`: the lower
      bound claimed in paper2 is false.  The solution proves this from the
      system on 9 sites and again from the system on 10 sites.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Each statement has the text that it has in `UpperBounds.lean`,
  `UpperBoundsClb.lean` or the counterexample modules.
  Do not edit by hand; change the generator and run it again.
-/

import TokenRing.Model

namespace TokenRing
namespace UpperBounds

/-! ## For each number of sites, the least product among the systems of this project -/

theorem upper_bound_3 :
    ∃ ms : List Nat, ms.length = 3 ∧ HasValidSystem ms ∧ listProd ms = 8 :=
  sorry

theorem upper_bound_4 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 24 :=
  sorry

theorem upper_bound_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 96 :=
  sorry

theorem upper_bound_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 288 :=
  sorry

theorem upper_bound_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 864 :=
  sorry

theorem upper_bound_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 2592 :=
  sorry

theorem upper_bound_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 7776 :=
  sorry

theorem upper_bound_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 23328 :=
  sorry

/-! ## The ternary strip `[2, 3, ..., 3, 2]`: product `4 * 3 ^ (n - 2)` -/

theorem strip_4 :
    ∃ ms : List Nat, ms.length = 4 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (4 - 2) :=
  sorry

theorem strip_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (5 - 2) :=
  sorry

theorem strip_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (6 - 2) :=
  sorry

theorem strip_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (7 - 2) :=
  sorry

theorem strip_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (8 - 2) :=
  sorry

theorem strip_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (9 - 2) :=
  sorry

theorem strip_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (10 - 2) :=
  sorry

/-! ## The strip statements for `n = 5, ..., 10` again, under the names of the CLB proofs -/

theorem strip_clb_5 :
    ∃ ms : List Nat, ms.length = 5 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (5 - 2) :=
  sorry

theorem strip_clb_6 :
    ∃ ms : List Nat, ms.length = 6 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (6 - 2) :=
  sorry

theorem strip_clb_7 :
    ∃ ms : List Nat, ms.length = 7 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (7 - 2) :=
  sorry

theorem strip_clb_8 :
    ∃ ms : List Nat, ms.length = 8 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (8 - 2) :=
  sorry

theorem strip_clb_9 :
    ∃ ms : List Nat, ms.length = 9 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (9 - 2) :=
  sorry

theorem strip_clb_10 :
    ∃ ms : List Nat, ms.length = 10 ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (10 - 2) :=
  sorry

end UpperBounds

/-! ## The lower bound claimed in paper2 is false -/

theorem N9.claimedLowerBound_false :
    ¬ ClaimedLowerBound :=
  sorry

theorem N10.claimedLowerBound_false :
    ¬ ClaimedLowerBound :=
  sorry

end TokenRing
