import DISFact

/-!
# Signature / axiom dump

Run with `lake env lean scripts/print_signatures.lean` (after `lake build`). For every
non-internal declaration in the `DISFact` namespace prints tab-separated lines

* `SIG  name  hash(type)  hash(value)  type`  (type pretty-printed with default `pp.all false`,
  one line, `value` hash only for definitions/instances; theorem proofs are not hashed);
* `AX   name  comma-separated axioms`  (theorems and definitions).

Used by `.github/workflows/contrib-check.yml` and `scripts/contrib_compare.py`, which compare the
output on the base and on the head of a contributor PR.
-/

open Lean Meta Elab Command

private def oneLine (s : String) : String :=
  ((s.replace "\n" " ").replace "\t" " ")

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.getRoot != `DISFact then continue
    if n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n then continue
    match ci with
    | .recInfo _ | .quotInfo _ => continue
    | _ => names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let some ci := env.find? n | continue
    let ty ← liftCoreM <| (MetaM.run' do
      let f ← ppExpr ci.type
      pure (oneLine (toString (f.pretty 100000))))
    let vh : UInt64 := match ci with
      | .defnInfo d => d.value.hash
      | _ => 0
    IO.println s!"SIG\t{n}\t{ci.type.hash}\t{vh}\t{ty}"
    match ci with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      let axs ← liftCoreM <| Lean.collectAxioms n
      IO.println s!"AX\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
    | _ => pure ()
