import Mathlib.Lean.Environment

/-! Standalone extraction for #344. Run after building DISFact.
The report reads compiled declarations without executing project initializers. -/

open Lean

/-- **[P5.1]** Print project edges, separating statement references from proof dependencies. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `DISFact }] {}
  let inProject := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | none => false
    | some idx => (env.allImportedModuleNames[idx.toNat]!).getRoot == `DISFact
  let target := `DISFact.dis_factorization_oneLoop
  unless env.contains target do throw (IO.userError s!"Missing {target}")
  let (axs, _) ← (collectAxioms target : CoreM (Array Name)).toIO
    { fileName := "", fileMap := default } { env }
  let mods := env.allImportedModuleNames.filter fun n => n.getRoot == `DISFact
  IO.println (Json.arr #[toJson (axs.map toString), toJson (mods.map toString)]).compress
  for modName in env.allImportedModuleNames, data in env.header.moduleData do
    unless modName.getRoot == `DISFact do continue
    for ci in data.constants do
      let deps := ci.getUsedConstantsAsSet
      let types := ci.type.getUsedConstants.toList.filter inProject
      let refs := deps.toList.filter inProject
      IO.println (Json.arr #[toJson ci.name.toString, toJson modName.toString,
        toJson (types.map toString), toJson (refs.map toString),
        toJson (deps.contains `sorryAx), toJson ci.isTheorem]).compress
