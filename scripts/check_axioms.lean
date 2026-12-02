import DISFact

/-!
# Axiom check for `dis_factorization`

Run with `lake env lean scripts/check_axioms.lean`. Prints the axioms of the main theorem and
fails (non-zero exit) if anything other than `propext`, `Classical.choice` or `Quot.sound`
appears. In particular it fails while any `sorry` (`sorryAx`) remains in the dependency cone.
-/

open Lean Elab Command

/-- Fail unless the named constant depends only on Lean's three standard axioms. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| Lean.collectAxioms n
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"{n} depends only on standard axioms: {axs.toList}"
  else
    throwError m!"{n} depends on non-standard axioms: {bad.toList}"

#print axioms DISFact.dis_factorization
#assert_standard_axioms DISFact.dis_factorization
