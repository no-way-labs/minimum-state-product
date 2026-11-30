/-
  Statements and axioms of the `LeanMn` theorems that the paper cites.

  Run from the directory `lean/` of the repository, against the compiled
  library (this command builds nothing):

      lake env lean ../probes/audit_v1.2/upper/leanmn_statements.lean

  The recorded output is `leanmn_statements.out` in this directory.
-/
import LeanMn.Main
open Lean Elab Command

/-! ## 1. The validity predicate and its parts -/

#print LeanMn.RingSpec
#print LeanMn.System
#print LeanMn.GoodCycle
#print LeanMn.badStep
#print LeanMn.converges
#print LeanMn.valid

/-! ## 2. The cited theorems -/

#check @LeanMn.M_4_upper
#check @LeanMn.M_4_lower
#check @LeanMn.M_4_eq_24
#check @LeanMn.upper_bound_small
#check @LeanMn.upper_bound_cert
#check @LeanMn.SK.not_converges_of_SK_nonempty

/-! ## 3. Their axioms -/

#print axioms LeanMn.M_4_upper
#print axioms LeanMn.M_4_lower
#print axioms LeanMn.M_4_eq_24
#print axioms LeanMn.upper_bound_small
#print axioms LeanMn.upper_bound_cert
#print axioms LeanMn.SK.not_converges_of_SK_nonempty

/-! ## 4. The ring size of the stored systems

`upper_bound_small` and `upper_bound_cert` do not state the number of
processors.  The stored systems have the expected one, by `rfl`. -/

example : LeanMn.w5System.rs.n = 5 := rfl
example : LeanMn.w6System.rs.n = 6 := rfl
example : LeanMn.w7System.rs.n = 7 := rfl
example : LeanMn.w8System.rs.n = 8 := rfl
example (n : Nat) (h4 : 4 ≤ n) : (LeanMn.cup2System n h4).rs.n = n := rfl

#eval (List.finRange 4).map LeanMn.w4optM
#eval (List.finRange 5).map LeanMn.w5M
#eval (List.finRange 6).map LeanMn.w6M
#eval (List.finRange 7).map LeanMn.w7M
#eval (List.finRange 8).map LeanMn.w8M
#eval (LeanMn.w4optGoodCycleCodes.length, LeanMn.w5GoodCycleCodes.length,
  LeanMn.w6GoodCycleCodes.length, LeanMn.w7GoodCycleCodes.length,
  LeanMn.w8GoodCycleCodes.length)

/-! ## 5. The compiled evaluations behind each theorem

For a theorem `T`, the command `#native_leaves T` lists the declarations of
`LeanMn` in the dependency closure of `T` whose proof term applies
`Lean.ofReduceBool` directly, that is, the facts closed by `native_decide`. -/

namespace AuditV12

def valueOf? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

partial def closure (env : Environment) (start : Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[start]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      let mut cs := ci.type.getUsedConstants
      if let some v := valueOf? ci then cs := cs ++ v.getUsedConstants
      for c in cs do
        unless visited.contains c do stack := stack.push c
  return visited

/-- Strip the prefix that Lean gives to private names, for printing. -/
def shortName (n : Name) : String :=
  (privateToUserName n).toString

elab "#native_leaves " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let cl := closure env n
  let mut leaves : Array String := #[]
  for c in cl.toList do
    if let some ci := env.find? c then
      if let some v := valueOf? ci then
        if v.getUsedConstants.contains ``Lean.ofReduceBool then
          leaves := leaves.push (shortName c)
  let sorted := leaves.qsort (· < ·)
  logInfo m!"{n}: {sorted.size} declarations closed by native_decide:\n{String.intercalate "\n" sorted.toList}"

end AuditV12

#native_leaves LeanMn.M_4_lower
#native_leaves LeanMn.M_4_upper
#native_leaves LeanMn.upper_bound_small
#native_leaves LeanMn.upper_bound_cert
