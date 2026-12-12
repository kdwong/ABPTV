import Lean

/-! Export a closed kernel expression as a table of subexpressions. Binder kinds,
names, de Bruijn indices, universes and projection indices are retained. -/

open Lean

private structure Table where
  seen : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def encode (e : Expr) : StateM Table Nat := do
  if let some i := (← get).seen[(⟨e⟩ : ExprStructEq)]? then return i
  let node ← match e with
    | .bvar i => pure <| Json.arr #["var", toJson i]
    | .sort u => pure <| Json.arr #["sort", toJson (reprStr u)]
    | .const n us => pure <| Json.arr #["const", toJson n.toString, toJson (us.map reprStr)]
    | .app f a => pure <| Json.arr #["app", toJson (← encode f), toJson (← encode a)]
    | .lam n a b k =>
      pure <| Json.arr #["lam", toJson n.toString, toJson (reprStr k), toJson (← encode a), toJson (← encode b)]
    | .forallE n a b k =>
      pure <| Json.arr #["forall", toJson n.toString, toJson (reprStr k), toJson (← encode a), toJson (← encode b)]
    | .letE n a v b nd =>
      pure <| Json.arr #["let", toJson n.toString, toJson nd, toJson (← encode a), toJson (← encode v), toJson (← encode b)]
    | .lit l => pure <| Json.arr #["literal", toJson (reprStr l)]
    | .proj n i v => pure <| Json.arr #["proj", toJson n.toString, toJson i, toJson (← encode v)]
    | .mdata _ body => return ← encode body
    | .fvar v => pure <| Json.arr #["free", toJson v.name.toString]
    | .mvar v => pure <| Json.arr #["meta", toJson v.name.toString]
  let t ← get
  let index := t.nodes.size
  set {t with seen := t.seen.insert ⟨e⟩ index, nodes := t.nodes.push node}
  return index

private def exprTable (e : Expr) : Json :=
  let (i,t) := (encode e).run {}
  Json.mkObj [("root",toJson i),("nodes",.arr t.nodes)]

private def references (e : Expr) : Array String :=
  (e.getUsedConstants.map Name.toString).qsort (· < ·)

private def className : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

def main (args : List String) : IO Unit := do
  let [file, output] := args | throw (IO.userError "Expected specification and output paths")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let getNames := fun (key : String) => IO.ofExcept do
    let ns : Array String ← fromJson? (← j.getObjVal? key)
    return ns.map String.toName
  let modules ← getNames "modules"
  let requested ← getNames "names"
  let allIn ← getNames "all_in"
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun n => {module := n}) {} (leakEnv := true)
  let mut names := requested
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if allIn.contains mod then names := names ++ data.constNames
  let ctx : Core.Context := {fileName := file, fileMap := default}
  IO.FS.withFile output .write fun out => do
    for name in names do
      let some info := env.find? name | throw (IO.userError s!"Declaration absent: {name}")
      let (axs, _) ← (Lean.collectAxioms (m := CoreM) name).toIO ctx { env := env }
      let body := info.value? (allowOpaque := true)
      let record := Json.mkObj [
        ("name", toJson name.toString), ("kind", toJson (className info)),
        ("universes", toJson (info.levelParams.map Name.toString)), ("type", exprTable info.type),
        ("type_constants", toJson (references info.type)),
        ("value_constants", toJson (body.map references)),
        ("definiens", if info.isDefinition then toJson (body.map exprTable) else Json.null),
        ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
      out.putStrLn record.compress
  IO.println s!"Exported {names.size} declarations."
