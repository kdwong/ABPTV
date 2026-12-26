import Lean

/-! Export references in the elaborated types and values of the project declarations. -/

open Lean

private def localRefs (projectNames : NameHashSet) (names : Array Name) : Array String :=
  names.filterMap fun name =>
    if projectNames.contains name then some name.toString else none

/-- Check the named hypothesis even when elaboration places its binder inside a cast. -/
private def usesParameter (parameter : String) (value : Expr) : Bool :=
  (value.find? fun
    | .lam name _ body _ => name.eraseMacroScopes.toString == parameter && body.hasLooseBVar 0
    | _ => false).isSome

def main (args : List String) : IO Unit := do
  let [mapping, output] := args
    | throw (IO.userError "Expected the declaration mapping and the output path.")
  let input ← IO.FS.readFile mapping
  let json ← IO.ofExcept (Json.parse input)
  let mappedArguments : Array (Array String) ← IO.ofExcept do
    fromJson? (← json.getObjVal? "arguments")
  let additional : Array String ← IO.ofExcept do
    fromJson? (← json.getObjVal? "additional_modules")
  let importRoot := (json.getObjValAs? String "import_root").toOption.getD "LanglandsLean"
  let imports := #[{ module := importRoot.toName }] ++ additional.map fun name =>
    { module := name.toName }
  initSearchPath (← findSysroot)
  let env ← importModules imports {} (leakEnv := true)
  let modules := (env.header.moduleNames.zip env.header.moduleData).filter
    fun (name, _) => (`LanglandsLean).isPrefixOf name
  let projectNames : NameHashSet := modules.foldl (init := {}) fun names (_, data) =>
    data.constNames.foldl (init := names) fun names name => names.insert name
  IO.FS.withFile output .write fun out => do
    let mut count := 0
    for (mod, data) in modules do
      for (name, info) in data.constNames.zip data.constants do
        let value := info.value? (allowOpaque := true)
        let typeRefs := info.type.getUsedConstants
        let valueRefs := value.map Expr.getUsedConstants
        let nameText := name.toString
        let parameters := mappedArguments.filterMap fun argument => do
          let target ← argument[1]?
          if target == nameText || name == .str name.getPrefix target then argument[2]? else none
        let externalRefs := (typeRefs ++ valueRefs.getD #[]).filterMap fun n =>
          if projectNames.contains n then none else some n.toString
        let row := Json.mkObj [
          ("name", toJson nameText),
          ("module", toJson mod.toString),
          ("external", toJson externalRefs),
          ("axiom", toJson info.isAxiom),
          ("type", toJson (localRefs projectNames typeRefs)),
          ("value", toJson (valueRefs.map (localRefs projectNames))),
          ("used_parameters", toJson (value.map fun expr => parameters.filter (usesParameter · expr))),
          ("sorry", toJson (typeRefs.contains `sorryAx || (valueRefs.getD #[]).contains `sorryAx))
        ]
        out.putStrLn row.compress
        count := count + 1
    IO.println s!"Recorded references for {count} declarations in {modules.size} project modules."
