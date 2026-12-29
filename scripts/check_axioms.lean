import DISFact

/-!
# Axiom check

Run with `lake env lean scripts/check_axioms.lean`.

* `#assert_standard_axioms` fails (non-zero exit) if anything other than `propext`,
  `Classical.choice` or `Quot.sound` appears. Used for `dis_factorization` (fails while any
  `sorry` (`sorryAx`) remains in its dependency cone) and for results that must already be
  axiom-clean: the abstract P3 [P3.A], the B9 certificate and fix [H2.v3], [H2.v9]–[H2.v11], [R.18], and the
  non-vacuity of H3 [H3.1].
* `#report_axioms` only reports (a warning if non-standard axioms appear, never an error). Used
  for proof targets in progress; `dis_factorization_oneLoop` is asserted since 2026-12-28 and
  no longer reported here.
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

/-- Report the axioms of the named constant; warn (but do not fail) on non-standard ones. -/
elab "#report_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| Lean.collectAxioms n
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"{n} depends only on standard axioms: {axs.toList}"
  else
    logWarning m!"{n} depends on non-standard axioms (expected while TODOs remain): {bad.toList}"

-- Must already be axiom-clean.
#assert_standard_axioms DISFact.Subtraction.remainder_isBigO_abstract
#assert_standard_axioms DISFact.eq_zero_of_isPurePole_div_msbarFactor_pow
#assert_standard_axioms DISFact.isPurePoleNear_div_msbarFactor_pow
#assert_standard_axioms DISFact.isPurePoleNear_msbarFactor_mul_inv_div
#assert_standard_axioms DISFact.Gamma_laurent_zero
#assert_standard_axioms DISFact.not_isPurePole_msbarFactor_mul_inv_div
#assert_standard_axioms DISFact.exists_collinearScaling_nontrivial

-- One-loop milestone, proved 2026-12-28.
#assert_standard_axioms DISFact.tendsto_sum_regionTermValue
#assert_standard_axioms DISFact.dis_factorization_oneLoop

-- Final target: fails while any `sorry` remains.
#print axioms DISFact.dis_factorization
#assert_standard_axioms DISFact.dis_factorization
