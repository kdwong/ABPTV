import Lean

/-! # Verification of applications and changes of parameter in Proposition 8.1 -/

namespace Langlands.RealCoveringGroups
open Lean Meta Elab Tactic

private def prop81KernelType (proof : Expr) : MetaM Expr := do
  let proof := ShareCommon.shareCommon (← instantiateMVars proof)
  if proof.hasMVar then throwError "the proof contains an unresolved metavariable"
  match Kernel.check (← getEnv) (← getLCtx) proof with
  | .ok type => return type
  | .error e => throwError "kernel type check failed: {e.toMessageData (← getOptions)}"

elab "note_checked_application " name:ident " := " fn:ident "[" args:term,* "]" : tactic => do
  instantiateMVarDeclMVars (← getMainGoal)
  withMainContext do
    let mut proof := (← getLocalDeclFromUserName fn.getId).toExpr
    let mut type ← inferType proof
    for arg in args.getElems do
      let .forallE _ domain body _ ← whnf type |
        throwErrorAt arg "the function has no further argument here"
      let value ← match arg with
        | `(term| inferInstance) => synthInstance domain
        | _ =>
          if let some localArg := (← getLCtx).findFromUserName? arg.raw.getId then
            pure localArg.toExpr
          else
            elabTerm arg none
      let value ← instantiateMVars value
      proof := mkApp proof value
      type := body.instantiate1 value
    let verifiedType ← prop81KernelType proof
    let (_, next) ← (← getMainGoal).note name.getId proof (some verifiedType)
    replaceMainGoal [next]

elab "transport_checked_parameter " equality:ident " using " source:ident : tactic => do
  instantiateMVarDeclMVars (← getMainGoal)
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (left, _) := target.consumeMData.iff? |
      throwError "expected a unitarity equivalence"
    let args := left.consumeMData.getAppArgs
    if args.size < 2 then throwError "the left side has too few arguments"
    let parameter := args[args.size - 2]!
    let equality ← elabTerm equality none
    let source ← elabTerm source none
    let some (domain, _, _) := (← inferType equality).eq? |
      throwError "expected an equality of parameters"
    let motive ← withLocalDeclD `parameter domain fun x => do
      let body := target.replace fun e => if e == parameter then some x else none
      mkLambdaFVars #[x] body
    let eqProof ← mkCongrArg motive equality
    let sourceType ← inferType source
    let candidate := mkApp4 (mkConst ``Eq.mpr [.zero]) target sourceType eqProof source
    let result ← prop81KernelType candidate
    match Kernel.isDefEq (← getEnv) (← getLCtx) result target with
    | .ok true => goal.assign candidate; replaceMainGoal []
    | .ok false => throwError "the transported proof has a different conclusion"
    | .error e => throwError "kernel equality check failed: {e.toMessageData (← getOptions)}"
private theorem prop81_conditional_eq {α : Sort u} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b :=
  congrArg (fun d : Decidable p ↦ @ite α p d a b) (Subsingleton.elim d₁ d₂)

private def prop81Close (goal : MVarId) (proof : Expr) : TacticM Unit := do
  let type ← prop81KernelType proof
  match Kernel.isDefEq (← getEnv) (← getLCtx) type (← goal.getType) with
  | .ok true => goal.assign proof; replaceMainGoal []
  | .ok false => throwError "the proof has a different conclusion"
  | .error e => throwError "kernel equality check failed: {e.toMessageData (← getOptions)}"

private def prop81Local (name : Name) : MetaM Expr := do
  return (← getLocalDeclFromUserName name).toExpr

elab "close_checked_with " name:ident : tactic => do
  let goal ← getMainGoal
  instantiateMVarDeclMVars goal
  goal.withContext do prop81Close goal (← prop81Local name.getId)

elab "close_checked_chain " first:ident " through " rest:ident,+ : tactic => do
  let goal ← getMainGoal
  instantiateMVarDeclMVars goal
  goal.withContext do
    let mut proof ← prop81Local first.getId
    for arg in rest.getElems do
      proof ← mkEqTrans proof (← prop81Local arg.getId)
    prop81Close goal proof

open Lean Meta in
private def prop81Conditional (e : Expr) : MetaM Expr := do
  let some e ← whnfUntil e ``ite | throwError "expected a conditional root multiplier"
  unless e.isAppOfArity ``ite 5 do throwError "expected a conditional root multiplier"
  return e

private def prop81CloseConditional (source : Option Name) : TacticM Unit := do
  let goal ← getMainGoal
  instantiateMVarDeclMVars goal
  goal.withContext do
    let target ← whnf (← goal.getType)
    let some (_, left, right) := target.eq? | throwError "expected an equality"
    let prior ← source.mapM (fun n ↦ do return ← prop81Local n)
    let first ← match prior with
      | none => pure left
      | some p => do
        let some (_, _, mid) := (← whnf (← inferType p)).eq? | throwError "expected an equality"
        pure mid
    let f ← prop81Conditional first
    let g ← prop81Conditional right
    let a := f.getAppArgs
    let b := g.getAppArgs
    let level ← getLevel a[0]!
    let eq := mkAppN (mkConst ``prop81_conditional_eq [level]) #[a[0]!, a[1]!, a[2]!, b[2]!, a[3]!, a[4]!]
    let proof ← match prior with
      | none => pure eq
      | some p => mkEqTrans p eq
    prop81Close goal proof

elab "close_checked_conditional" : tactic => prop81CloseConditional none

elab "close_checked_conditional_from " h:ident : tactic => prop81CloseConditional (some h.getId)

elab "prop81_step " _label:str body:tacticSeq : tactic =>
  Core.withCurrHeartbeats <| Term.withoutErrToSorry <| withoutRecover <| evalTactic body

elab "check_without_recovery " ts:tacticSeq : tactic =>
  Lean.Elab.Term.withoutErrToSorry <|
    Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic ts

end Langlands.RealCoveringGroups
