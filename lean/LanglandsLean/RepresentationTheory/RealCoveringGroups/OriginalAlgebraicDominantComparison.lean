import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientBorelLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLeviNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLinearLeviEquation83b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLeviAmbientComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Proposition81Reduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSpecifiedSphericalComparison

/-! # The two original algebraic Levi applications at a dominant parameter -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts originalComponentIsogenyLieGroup
  originalComponentIsogenyT2 originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  tangentFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing

section RetainedFactorBases

attribute [local instance] leviFactorTangentFiniteDimensional

set_option maxHeartbeats 2500000 in
private theorem realizedRetainedFactorBases
    {I J M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ M N} {Δ : P.Base}
    {G : ConnectedDynkinSubdiagram Δ → Grp (Over S)}
    (original : OriginalSubdiagramRealization Δ G) (retained : J ↪ Δ.support) :
    letI := original.geometry.affine
    letI := original.geometry.smooth
    letI := original.geometry.geometricallyConnected
    letI := original.geometry.killing
    let D := retainedDynkinComponentSubdiagram retained
    let r := Relation.EqvGen.setoid (fun x y : J ↦ x ≠ y ∧ P.pairing (retained x) (retained y) ≠ 0)
    ∃ e : ∀ i : Quotient r, {x : J // Quotient.mk r x = i} ≃
      (original.geometry.based (D i)).base.support,
      ∀ (i : Quotient r) (x y : {x : J // Quotient.mk r x = i}),
        let g := original.geometry.based (D i)
        letI := g.isCartan
        letI := g.triangularizable
        (rootSystem g.cartan).pairing (e i x) (e i y) =
          P.pairing (retained x.val) (retained y.val) := by
  let := original.geometry.affine
  let := original.geometry.smooth
  let := original.geometry.geometricallyConnected
  let := original.geometry.killing
  exact retainedDynkinComponent_factorBases retained
    (fun E ↦ (original.geometry.based E).base.support)
    (fun E ↦
      let g := original.geometry.based E
      letI := g.isCartan
      letI := g.triangularizable
      fun x y ↦ (rootSystem g.cartan).pairing x y)
    original.vertices original.pairing

end RetainedFactorBases

/-- The associated Cartan map on a connected subdiagram has the prescribed
simple-coroot multipliers. -/
private theorem indexed_associatedCartanMap_coroot
    {I M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ M N} {Δ : P.Base}
    {G Gℓ : ConnectedDynkinSubdiagram Δ → Grp (Over S)}
    {original : OriginalSubdiagramRealization Δ G}
    (reference : OriginalAssociatedSubdiagramRealization original Gℓ)
    (E : ConnectedDynkinSubdiagram Δ) :
    letI := original.geometry.affine E
    letI := original.geometry.smooth E
    letI := original.geometry.geometricallyConnected E
    letI := original.geometry.killing E
    letI := reference.geometry.affine E
    letI := reference.geometry.smooth E
    letI := reference.geometry.geometricallyConnected E
    letI := reference.geometry.killing E
    let g := original.geometry.based E
    let gℓ := reference.geometry.based E
    letI := g.isCartan
    letI := g.triangularizable
    letI := gℓ.isCartan
    letI := gℓ.triangularizable
    let e := reference.vertices E
    let Q := rootSystem g.cartan
    ∀ x : g.base.support,
      reference.associatedCartanMap E ((rootSystem gℓ.cartan).coroot (e x)) =
        (if Q.IsG2 ∨ ∀ β, (Q.posRootForm ℤ).rootLength β ≤
          (Q.posRootForm ℤ).rootLength x then (2 : ℝ) else 1) • Q.coroot x := by
  let := original.geometry.affine E
  let := original.geometry.smooth E
  let := original.geometry.geometricallyConnected E
  let := original.geometry.killing E
  let := reference.geometry.affine E
  let := reference.geometry.smooth E
  let := reference.geometry.geometricallyConnected E
  let := reference.geometry.killing E
  intro g gℓ e Q x
  exact g.associatedCartanMap_coroot gℓ e x

/-- The image of a coroot basis vector under a linear equivalence. -/
private theorem mappedCoweight_apply
    {I M N A : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup A] [Module ℝ A] {P : RootPairing I ℝ M N}
    [P.IsRootSystem] (b : P.Base) (c : N ≃ₗ[ℝ] A) (x : b.support) :
    (b.toCoweightBasis.map c) x = c (P.coroot x) :=
  (Module.Basis.map_apply b.toCoweightBasis c x).trans
    (congrArg (fun v : N ↦ c v) (b.toCoweightBasis_apply x))

open Lean Meta Elab Tactic in
private def prop81KernelType (proof : Expr) : MetaM Expr := do
  let proof := ShareCommon.shareCommon (← instantiateMVars proof)
  if proof.hasMVar then throwError "the proof contains an unresolved metavariable"
  match Kernel.check (← getEnv) (← getLCtx) proof with
  | .ok type => return type
  | .error e => throwError "kernel type check failed: {e.toMessageData (← getOptions)}"

open Lean Meta Elab Tactic in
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

open Lean Meta Elab Tactic in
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
open Lean Meta Elab Tactic in
elab "close_checked_with " name:ident : tactic => do
  instantiateMVarDeclMVars (← getMainGoal)
  withMainContext do
    let goal ← getMainGoal
    let proof := (← getLocalDeclFromUserName name.getId).toExpr
    let target ← goal.getType
    let type ← prop81KernelType proof
    match Kernel.isDefEq (← getEnv) (← getLCtx) type target with
    | .ok true => goal.assign proof; replaceMainGoal []
    | .ok false => throwError "the supplied proof has a different conclusion"
    | .error e => throwError "kernel equality check failed: {e.toMessageData (← getOptions)}"



open Lean Meta Elab Tactic in
elab "close_checked_trans " first:ident " then " second:ident : tactic => do
  instantiateMVarDeclMVars (← getMainGoal)
  withMainContext do
    let goal ← getMainGoal
    let p := (← getLocalDeclFromUserName first.getId).toExpr
    let q := (← getLocalDeclFromUserName second.getId).toExpr
    let pType ← inferType p
    let some (type, left, middle) := pType.eq? | throwError "expected the first equality"
    let some (_, _, right) := (← inferType q).eq? | throwError "expected the second equality"
    let .const _ levels := pType.getAppFn | throwError "expected Eq"
    let proof := mkAppN (mkConst ``Eq.trans levels) #[type, left, middle, right, p, q]
    let result ← prop81KernelType proof
    match Kernel.isDefEq (← getEnv) (← getLCtx) result (← goal.getType) with
    | .ok true => goal.assign proof; replaceMainGoal []
    | .ok false => throwError "the equality has a different conclusion"
    | .error e => throwError "kernel equality check failed: {e.toMessageData (← getOptions)}"

open Lean Meta Elab Tactic in
elab "close_checked_conditional" : tactic => do
  instantiateMVarDeclMVars (← getMainGoal)
  withMainContext do
    let goal ← getMainGoal
    let target ← whnf (← goal.getType)
    let some (type, first, second) := target.eq? |
      throwError "expected equality of conditional scalars"
    let rec unfoldHead (expression : Expr) (fuel : Nat) : MetaM Expr := do
      match fuel with
      | 0 => return expression
      | fuel + 1 =>
        let expression := expression.consumeMData.headBeta
        match expression.getAppFn with
        | .fvar id =>
          let declaration ← getFVarLocalDecl (.fvar id)
          if let some value := declaration.value? then
            unfoldHead (mkAppN value expression.getAppArgs) fuel
          else
            return expression
        | .letE _ _ value body _ =>
          unfoldHead (mkAppN (body.instantiate1 value) expression.getAppArgs) fuel
        | _ => return expression
    let first ← unfoldHead first 30
    let second ← unfoldHead second 30
    unless first.isAppOfArity (Name.mkSimple "ite") 5 &&
        second.isAppOfArity (Name.mkSimple "ite") 5 do
      throwError "expected two conditional scalars"
    let a := first.getAppArgs
    let b := second.getAppArgs
    let .const _ levels := first.getAppFn | throwError "expected ite"
    let sameCondition ← mkEqRefl a[1]!
    let trueCase ← withLocalDeclD (Name.mkSimple "condition") b[1]! fun h => do
      mkLambdaFVars #[h] (← mkEqRefl a[3]!)
    let negative := mkApp (mkConst ``Not) b[1]!
    let falseCase ← withLocalDeclD (Name.mkSimple "condition") negative fun h => do
      mkLambdaFVars #[h] (← mkEqRefl a[4]!)
    let mut proof := mkConst ``ite_congr levels
    let mut proofType ← inferType proof
    repeat
      let body ← whnf proofType
      let .forallE binder _ rest info := body | break
      let value ←
        if info.isInstImplicit then pure b[2]!
        else match binder.toString with
        | "α" => pure type
        | "b" => pure a[1]!
        | "c" => pure b[1]!
        | "x" => pure a[3]!
        | "y" => pure a[4]!
        | "u" => pure b[3]!
        | "v" => pure b[4]!
        | "s" => pure a[2]!
        | "h₁" => pure sameCondition
        | "h₂" => pure trueCase
        | "h₃" => pure falseCase
        | _ => throwError "unexpected conditional congruence argument {binder}"
      proof := mkApp proof value
      proofType := rest.instantiate1 value
    let result ← prop81KernelType proof
    match Kernel.isDefEq (← getEnv) (← getLCtx) result target with
    | .ok true => goal.assign proof; replaceMainGoal []
    | .ok false => throwError "the conditional equality has a different conclusion"
    | .error e => throwError "kernel equality check failed: {e.toMessageData (← getOptions)}"

open Lean Elab Tactic in
elab "prop81_step " label:str body:tacticSeq : tactic => do
  let dir : System.FilePath := "tmp/prop81/proposition81-remaining/stage-retry-kernel-explicit"
  let name := label.getString
  let mut attempt := 0
  let mut next := body.raw
  let mut origin := "source"
  repeat
    let previous ← Tactic.saveState
    IO.FS.writeFile (dir / (name ++ ".state")) ("checking " ++ origin)
    try
      Core.withCurrHeartbeats <| Term.withoutErrToSorry <| withoutRecover <| evalTactic next
      IO.FS.writeFile (dir / (name ++ ".state")) ("accepted " ++ origin)
      break
    catch e =>
      let message ← e.toMessageData.toString
      previous.restore true
      IO.FS.writeFile (dir / (name ++ "." ++ toString attempt ++ ".error")) message
      IO.FS.writeFile (dir / (name ++ ".state")) ("failed " ++ origin)
      repeat
        attempt := attempt + 1
        let file := dir / (name ++ "." ++ toString attempt ++ ".tactic")
        while !(← file.pathExists) do
          IO.sleep 1000
          Core.checkInterrupted
        let replacement ← IO.FS.readFile file
        match Parser.runParserCategory (← getEnv) `tactic replacement file.toString with
        | .ok syntaxTree =>
          next := syntaxTree
          origin := file.fileName.getD name
          break
        | .error parseError =>
          IO.FS.writeFile (dir / (name ++ "." ++ toString attempt ++ ".error")) parseError
          IO.FS.writeFile (dir / (name ++ ".state")) ("parse error in " ++ file.toString)

elab "check_without_recovery " ts:tacticSeq : tactic =>
  Lean.Elab.Term.withoutErrToSorry <|
    Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic ts

set_option maxHeartbeats 2500000 in
private theorem geometricLeviFactor_spherical_and_cartan_square_coordinates
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    [IsAffine (T₁ : Grp (Over S)).X.left] [IsAffine (T₂ : Grp (Over S)).X.left]
    [Smooth (T₁ : Grp (Over S)).X.hom] [Smooth (T₂ : Grp (Over S)).X.hom]
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (a₁ : LieSubalgebra ℝ (Tangent G₁)) [a₁.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₁ (Tangent G₁)]
    (a₂ : LieSubalgebra ℝ (Tangent G₂)) [a₂.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₂ (Tangent G₂)]
    (Y₁ : a₁) (Y₂ : a₂)
    (c₁ : a₁ ≃ₗ[ℝ] Model (T₁ : Grp (Over S))) (c₂ : a₂ ≃ₗ[ℝ] Model (T₂ : Grp (Over S)))
    (m₁ : subgroupSchemePoints G₁ B₁ pt →*
      ↥(subgroupSchemePoints G₁ B₁ pt ⊓ cartanFixedSubgroup θ₁))
    (m₂ : subgroupSchemePoints G₂ B₂ pt →*
      ↥(subgroupSchemePoints G₂ B₂ pt ⊓ cartanFixedSubgroup θ₂))
    (log₁ : subgroupSchemePoints G₁ B₁ pt →* Multiplicative (Model (T₁ : Grp (Over S))))
    (log₂ : subgroupSchemePoints G₂ B₂ pt →* Multiplicative (Model (T₂ : Grp (Over S))))
    (hGeom₁ : IsOriginalGeometricBorelFactorization G₁ T₁ B₁ θ₁ a₁ Y₁ c₁ m₁ log₁)
    (hGeom₂ : IsOriginalGeometricBorelFactorization G₂ T₂ B₂ θ₂ a₂ Y₂ c₂ m₂ log₂):
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    let K₂ := cartanFixedSubgroup θ₂
    ∀ [IsKilling ℝ (Tangent G₁)] [LieAlgebra.IsSimple ℝ (Tangent G₁)]
      [IsKilling ℝ (Tangent G₂)] [LieAlgebra.IsSimple ℝ (Tangent G₂)]
      {I J I' V W V' W' Y V'' Y' X X' : Type} [Finite I] [Finite J] [Nonempty J]
      [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
      [AddCommGroup Y] [Module ℝ Y]
      [AddCommGroup V''] [Module ℝ V'']
      [AddCommGroup Y'] [Module ℝ Y']
      [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
      (P : RootPairing I ℝ V W) (Q : RootPairing J ℝ V' W')
      [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
      [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
      (Δ : P.Base) (Δ' : Q.Base) (s : Δ'.support ↪ Δ.support)
      (hpair : ∀ i j : Δ'.support, Q.pairingIn ℤ i j = P.pairingIn ℤ (s i) (s j))
      (B : P.RootPositiveForm ℤ) (B' : Q.RootPositiveForm ℤ)
      (b₁ : (IsKilling.rootSystem a₁).Base) (b₂ : (IsKilling.rootSystem a₂).Base)
      (v₁ : Δ'.support ≃ b₁.support) (v₂ : Δ'.support ≃ b₂.support)
      (P' : RootPairing I' ℝ Y' Y) (e : I' → I)
      (v : Δ'.support → I') (hv : ∀ i, e (v i) = (s i).val)
      (hpair₂ : ∀ i j, (IsKilling.rootSystem a₂).pairing (v₂ i) (v₂ j) =
        P'.pairing (v i) (v j))
      (D : Y →ₗ[ℝ] W) (D₁ : a₁ →ₗ[ℝ] W')
      (k l : I' → ℝ)
      (hcoroot : ∀ i, D (P'.coroot i) = k i • P.coroot (e i))
      (hroot : ∀ i x, P.toLinearMap (P.root (e i)) (D x) =
        l i * P'.toLinearMap (P'.root i) x)
      (c : W ≃ₗ[ℝ] X) (c' : Y ≃ₗ[ℝ] X')
      (c_H : W' ≃ₗ[ℝ] V'')
      (d_H : V'' →ₗ[ℝ] X) (d_H' : Model A₂ →ₗ[ℝ] X')
      (hu₁ : ∀ i : Δ'.support, d_H (c_H (Q.coroot i)) = c (P.coroot (s i)))
      (hu₂ : ∀ i : Δ'.support,
        d_H' (c₂ ((IsKilling.rootSystem a₂).coroot (v₂ i))) = c' (P'.coroot (v i))),
    let covered := ∃ i : Δ'.support, P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength (s i)
    let d (i : Δ.support) : ℝ :=
      if P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength i then 2 else 1
    let d₁ (i : Δ'.support) : ℝ :=
      if covered ∧ (Q.IsG2 ∨ ∀ k, B'.rootLength k ≤ B'.rootLength i) then 2 else 1
    (∀ i : Δ'.support, k (v i) =
      (if P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength (s i) then (2 : ℝ) else 1)) →
    (∀ i j : Δ'.support, d₁ i * (IsKilling.rootSystem a₁).pairing (v₁ i) (v₁ j) =
      d₁ j * Q.pairing i j) →
    (∀ i : Δ'.support, D₁ ((IsKilling.rootSystem a₁).coroot (v₁ i)) = d₁ i • Q.coroot i) →
    let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 Y₁)).image
      (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
    let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 Y₂)).image
      (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
    let D_norm := c.toLinearMap.comp (D.comp c'.symm.toLinearMap)
    let D_ref := c_H.toLinearMap.comp (D₁.comp c₁.symm.toLinearMap)
    ∃ F : Model A₂ ≃ₗ[ℝ] Model A₁,
      D_norm.comp d_H' = d_H.comp (D_ref.comp F.toLinearMap) ∧
      ∀ ν : Model A₁ →ₗ[ℝ] ℂ,
        SphericalPrincipalSeriesUnitarizable (F := Model G₁) Q₁ K₁ m₁ log₁ roots₁ ν ↔
          SphericalPrincipalSeriesUnitarizable (F := Model G₂) Q₂ K₂ m₂ log₂ roots₂ (ν.comp F.toLinearMap) := by
  intro A₁ A₂ Q₁ Q₂ K₁ K₂
    _ _ _ _ I J I' V W V' W' Y V'' Y' X X' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    P Q _ _ _ _ _ _ Δ Δ' s hpair B B' b₁ b₂ v₁ v₂ P' e' v hv hpair₂ D D₁ k l hcoroot hroot
    c c' c_H d_H d_H' hu₁ hu₂ covered d d₁ hscale h₁ hD₁ roots₁ roots₂ D_norm D_ref
  have hscaleCoordinates (i : Δ'.support) : k (v i) = d (s i) := by
    simpa only [d] using hscale i
  obtain ⟨h₂, hD⟩ := associatedLevi_scaled_pairing_and_restriction
    P P' (IsKilling.rootSystem a₂) e' D k l hcoroot hroot (fun i ↦ (s i).val) v
    (fun i ↦ (v₂ i).val) hv hpair₂ c' c₂ d_H' hu₂
  let u₁ := c.symm.toLinearMap.comp (d_H.comp c_H.toLinearMap)
  let u₂ := c'.symm.toLinearMap.comp (d_H'.comp c₂.toLinearMap)
  have hu₁' (i : Δ'.support) : u₁ (Q.coroot i) = P.coroot (s i) := by
    change c.symm (d_H (c_H (Q.coroot i))) = _
    rw [hu₁, c.symm_apply_apply]
  have hd₁ : c.toLinearMap.comp (u₁.comp c_H.symm.toLinearMap) = d_H := by
    apply LinearMap.ext
    intro x
    change c (c.symm (d_H (c_H (c_H.symm x)))) = d_H x
    rw [c.apply_symm_apply, c_H.apply_symm_apply]
  have hd₂ : c'.toLinearMap.comp (u₂.comp c₂.symm.toLinearMap) = d_H' := by
    apply LinearMap.ext
    intro x
    change c' (c'.symm (d_H' (c₂ (c₂.symm x)))) = d_H' x
    rw [c'.apply_symm_apply, c₂.apply_symm_apply]
  obtain ⟨e, hmap, hcartan⟩ := exists_linearLeviFactor_lieEquiv_and_normalized_square
    P Q Δ Δ' s hpair B B' b₁ b₂ v₁ v₂ u₁ u₂ D D₁ c c' c_H c₂ c₁ hu₁'
    (fun i j ↦ by simpa only [hscaleCoordinates] using h₂ i j) h₁
    (fun i ↦ by
      change D (c'.symm (d_H' (c₂ ((IsKilling.rootSystem a₂).coroot (v₂ i))))) =
        d (s i) • P.coroot (s i)
      rw [← hscaleCoordinates i]
      exact hD i) hD₁
  let F := c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁)
  exact ⟨F, by simpa only [hd₁, hd₂] using hcartan,
    original_geometric_sphericalComparison_of_borelFactorizations
      G₁ G₂ T₁ B₁ T₂ B₂ θ₁ θ₂ a₁ a₂ Y₁ Y₂ c₁ c₂ m₁ m₂ log₁ log₂ hGeom₁ hGeom₂ e hmap⟩

#print axioms geometricLeviFactor_spherical_and_cartan_square_coordinates
run_cmd do (← IO.getStdout).flush

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 32000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- Apply (8.2)(b) to the original algebraic Levi and (8.3)(b) to its
associated algebraic Levi. Match the two component tests using (8.4)
and apply the assumed induction equivalences.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
theorem originalAlgebraicLevis_dominant_ambientUnitary_iff
    {V : Type}
    {U : Type}
    {X : Type}
    [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup U]
    [NormedSpace ℂ U]
    [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U]
    [Module.Finite ℂ U]
    [Group X]
    [TopologicalSpace X]
    [IsTopologicalGroup X]
    [T2Space X]
    [ConnectedSpace X]
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X)
    (hC : IsTopologicalDoubleCover C)
    (B_alg : Subobject G)
    (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (c : a ≃ₗ[ℝ] V)
    (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base)
    (Y : a)
    (ℓ : (subgroupSchemePoints G B_alg pt) →* Multiplicative V)
    (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) U)
    {V' : Type}
    [NormedAddCommGroup V']
    [NormedSpace ℝ V']
    [FiniteDimensional ℝ V']
    (G' : Grp (Over S))
    [IsAffine G'.X.left]
    [Smooth G'.X.hom]
    [GeometricallyConnected G'.X.hom]
    [IsKilling ℝ (Tangent G')]
    [IsSimple ℝ (Tangent G')]
    (B_alg' : Subobject G')
    (θ' : MulAut (RP G'))
    (a' : LieSubalgebra ℝ (Tangent G'))
    [a'.IsCartanSubalgebra]
    [IsTriangularizable ℝ a' (Tangent G')]
    (c' : a' ≃ₗ[ℝ] V')
    (D : a' ≃ₗ[ℝ] a)
    (Δ' : (rootSystem a').Base)
    (Y' : a')
    (ℓ' : (subgroupSchemePoints G' B_alg' pt) →* Multiplicative V')
    (κ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (rootMatch : a'.root ≃ a.root)
    (kD : a'.root → ℝ)
    (lD : a'.root → ℝ)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (G'_E : ConnectedDynkinSubdiagram Δ' → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (linear : OriginalSubdiagramRealization Δ' G'_E)
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (U_G : Prop)
    (U_G' : Prop)
    (hLog : OriginalBorelLogarithmInCompatibleCharts (subgroupSchemePoints G B_alg pt) a c ℓ)
    (hLog' : OriginalBorelLogarithmInCompatibleCharts (subgroupSchemePoints G' B_alg' pt) a' c' ℓ')
    (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (hYsimple : ∀ α : Δ.support, 0 < α.val.val Y)
    (hYsimple' : ∀ α : Δ'.support, 0 < α.val.val Y')
    (hBase : ∀ α, α ∈ Δ'.support ↔ rootMatch α ∈ Δ.support)
    (hD : ∀ α, D (coroot α.val) = kD α • coroot (rootMatch α).val)
    (hDr : ∀ α x, (rootMatch α).val (D x) = lD α * α.val x)
    (hScaleD : ∀ α, kD α = if (rootSystem a).IsG2 ∨
      (∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
        ((rootSystem a).posRootForm ℤ).rootLength (rootMatch α)) then 2 else 1)
    (T : Subobject G) (T' : Subobject G')
    (datum : OriginalSimpleFactorBorelDatum G T B_alg θ a Y)
    (datum' : OriginalSimpleFactorBorelDatum G' T' B_alg' θ' a' Y')
    {E_T E_KC : Type}
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T] [CompleteSpace E_T]
    [ChartedSpace E_T (borelThetaIntersection θ (subgroupSchemePoints G B_alg pt))]
    [LieGroup 𝓘(ℝ, E_T) ∞ (borelThetaIntersection θ (subgroupSchemePoints G B_alg pt))]
    [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
    [ChartedSpace E_KC (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G)
    (ξ : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, E_KC)) (IA := 𝓘(ℝ, E_T))
      C (subgroupSchemePoints G B_alg pt) (cartanFixedSubgroup θ)
      (compactCartanIntersection θ (subgroupSchemePoints G B_alg pt)) θ hs hi a φ ξ)
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) x = φ α (sl2TangentLieEquiv x))
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ)
    (hgenκ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage (subgroupSchemePoints G B_alg pt)).comap
      (C.preimage (cartanFixedSubgroup θ)).subtype).subtype))
    (hκlevel : letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ (compactRootVectors hR) (1 / 2))
    (hκ' : ∀ z : (Subgroup.connectedComponentOfOne (RP G')).comap (cartanFixedSubgroup θ').subtype,
      κ' (z : cartanFixedSubgroup θ') = 1)
    (h : OriginalAlgebraicLeviHypotheses G C hC B_alg θ a c ν Δ Y ℓ
      κ G' B_alg' θ' a' c' D Δ' Y' ℓ' κ'
      G_E G'_E Gℓ_E X_E C_E orig hC_E linear reference U_G U_G') : U_G ↔ U_G' := by
  check_without_recovery
    classical
    unfold OriginalAlgebraicLeviHypotheses at h
    obtain ⟨h82a, h83a, hrealFactor, _⟩ := h
    let hT := datum.maximalTorus
    let hSplit := datum.splitTorus
    let hB_alg := isClosedSubgroupScheme_of_geometricBorel G B_alg datum.borel
    let : IsClosedImmersion B_alg.arrow.hom.hom.left := hB_alg
    let : IsAffine (B_alg : Grp (Over S)).X.left :=
      isAffine_of_isAffineHom B_alg.arrow.hom.hom.left
    let : Smooth (B_alg : Grp (Over S)).X.hom :=
      (smooth_geometricallyConnected_of_geometricBorel G B_alg datum.borel).1
    let : GeometricallyConnected (B_alg : Grp (Over S)).X.hom :=
      (smooth_geometricallyConnected_of_geometricBorel G B_alg datum.borel).2
    let j := Subobject.ofLE T B_alg datum.torus_le_borel
    let hj := Subobject.ofLE_arrow datum.torus_le_borel
    obtain ⟨ϑ, hϑ, hreal, hc⟩ := datum.compactRealForm
    let hCartan := datum.cartanIntersection
    let ha := datum.torusImage
    let hY := datum.regular
    let ambient := originalSimpleFactorBorelRealization G T B_alg θ a Y datum
    let B := subgroupSchemePoints G B_alg pt
    let A := borelThetaIntersection θ B
    let K := cartanFixedSubgroup θ
    let I := imaginaryParameterElement a ν
    let s := lieGroupExp (I := Chart G) (I : Tangent G)
    let L_alg := algebraicRealPointCentralizer G s
    let L := subgroupSchemePoints G L_alg pt
    let BL := B.comap L.subtype
    let KL := K.comap L.subtype
    let R₀ : Set a.root := {α ∈ Δ.support | (ν (coroot α.val)).im = 0}
    let rₛ := Relation.EqvGen.setoid (fun x y : R₀ ↦ x ≠ y ∧ (rootSystem a).pairing x y ≠ 0)
    let J := Quotient rₛ
    let E (i : J) : Set R₀ := {x | Quotient.mk rₛ x = i}
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine (T : Grp (Over S)).X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth (T : Grp (Over S)).X.hom := hSplit.smooth
    obtain ⟨eT, χ, cT, heT, hχ, hχd, hcTd⟩ :=
      originalSplitBorel_algebraicRoots_of_upperWeights G T B_alg θ a C hC Y datum
        (fun α ↦ φ α sl2E) (fun α ↦ weightSpace_le_genWeightSpace (Tangent G) _
          (hR.2.2.2.2.2 α).1.2.2.2.1)
    have hκend (α : a.root) : ¬ Module.End.HasEigenvalue (κ (ξ α Real.pi)) (-1) := by
      let := complexModuleReal U
      let := complexModuleScalarTower U
      let r := (hR.2.2.2.2.2 α).2.1
      have hperiod := IsNormalizedRootRotation.four_pi_of_integrates C hC K
        r (hR.2.2.2.2.2 α).1.1 (p α) (hp α) (hdp α)
      exact not_hasEigenvalue_neg_one_of_pseudospherical_rotation inferInstance κ hκ
        (ξ α) r.1 r.2.1 r.2.2.1 hperiod (hκlevel.2 α)
    let includeRoots : R₀ ↪ Δ.support :=
      { toFun := fun x ↦ ⟨x.val, x.property.1⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun x : Δ.support ↦ x.val) h) }
    let E_sub (i : J) := retainedDynkinComponentSubdiagram includeRoots i
    let H i := G_E (E_sub i)
    let : ∀ i, IsAffine (H i).X.left := fun i ↦ orig.geometry.affine (E_sub i)
    let : ∀ i, Smooth (H i).X.hom := fun i ↦ orig.geometry.smooth (E_sub i)
    let : ∀ i, GeometricallyConnected (H i).X.hom := fun i ↦ orig.geometry.geometricallyConnected (E_sub i)
    let : ∀ i, IsKilling ℝ (Tangent (H i)) := fun i ↦ orig.geometry.killing (E_sub i)
    let : ∀ i, IsSimple ℝ (Tangent (H i)) := fun i ↦ orig.geometry.simple (E_sub i)
    let : ∀ i, ConnectedSpace (RP (H i)) := fun i ↦ orig.connected (E_sub i)
    let geo_H i := orig.geometry.based (E_sub i)
    let T_H i := (geo_H i).torus
    let B_alg_H i := (geo_H i).borel
    let θ_H i := (geo_H i).involution
    let aH i := (geo_H i).cartan
    let : ∀ i, (aH i).IsCartanSubalgebra := fun i ↦ (geo_H i).isCartan
    let : ∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i)) := fun i ↦ (geo_H i).triangularizable
    let ΔH i := (geo_H i).base
    run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Constructing the covering factor bases"
    obtain ⟨eH, hpair⟩ := realizedRetainedFactorBases orig includeRoots
    let YH i := (geo_H i).direction
    let hYH i := (geo_H i).directionPositive
    let hH i := orig.simplyConnected (E_sub i)
    let hBorel_H i := (geo_H i).borelDatum
    let hT_H i := (hBorel_H i).maximalTorus.1
    let hSplit_H i := (hBorel_H i).splitTorus
    let hCartan_H i := (hBorel_H i).cartanIntersection
    let B_H i := subgroupSchemePoints (H i) (B_alg_H i) pt
    let K_H i := cartanFixedSubgroup (θ_H i)
    let : ∀ i, IsAffine (T_H i : Grp (Over S)).X.left := fun i ↦
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
    let : ∀ i, Smooth (T_H i : Grp (Over S)).X.hom := fun i ↦ (hSplit_H i).smooth
    let A_H i := Model (T_H i : Grp (Over S))
    let Borel_H i := originalSimpleFactorBorelRealization (H i) (T_H i)
      (B_alg_H i) (θ_H i) (aH i) (YH i) (hBorel_H i)
    let F_B i := Fin (Borel_H i).borelDimension → ℝ
    let F_K i := Fin (Borel_H i).compactDimension → ℝ
    let : ∀ i, ChartedSpace (F_B i) (B_H i) := fun i ↦ (Borel_H i).borelChart
    let : ∀ i, ChartedSpace (F_K i) (K_H i) := fun i ↦ (Borel_H i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_B i) ∞ (B_H i) := fun i ↦ (Borel_H i).borelGroup
    let : ∀ i, LieGroup 𝓘(ℝ, F_K i) ∞ (K_H i) := fun i ↦ (Borel_H i).compactGroup
    let : ∀ i, CompactSpace (K_H i) := fun i ↦ (Borel_H i).compact
    let : ∀ i, CompleteSpace (F_B i) := fun i ↦ FiniteDimensional.complete ℝ _
    let norm_H i := (Borel_H i).normalization
    let hθ_H i := (Borel_H i).involutionSmooth
    let hθi_H i := (Borel_H i).inverseInvolutionSmooth
    let hTor i := (hBorel_H i).torusImage
    let cH i := (norm_H i).coordinates
    let hBH i := (norm_H i).borelSmooth
    let hBHi i := (norm_H i).borelDifferentialInjective
    let hBHr i := (norm_H i).borelTangentImage
    let hcen i := (norm_H i).centerFinite
    let hcentK i := (norm_H i).center_le_compact
    let m_H i := (norm_H i).retraction
    let : ∀ i, SimplyConnectedSpace (m_H i).ker := fun i ↦ (norm_H i).kernelSimplyConnected
    let : ∀ i, LocallyPathConnectedSpace (m_H i).ker := fun i ↦
      (norm_H i).kernelLocallyPathConnected
    let hm_H i := (norm_H i).retractionContinuous
    let hret_H i := (norm_H i).retractionFixesCartan
    let bH i := (norm_H i).borelFactor
    let kH i := (norm_H i).compactFactor
    let hbH i := (norm_H i).borelFactorSmooth
    let hkH i := (norm_H i).compactFactorSmooth
    let hBK_H i := (norm_H i).product
    let ℓH i := (norm_H i).logarithm
    let hℓH i := (norm_H i).logarithmSmooth
    let hBHLog i := (norm_H i).logarithmDifferential
    let hsurj_H i := (norm_H i).logarithmDifferentialSurjective
    let htrace_H i := (norm_H i).logarithmTrace
    let hGeom i := (norm_H i).geometric
    let rH (i : J) := (Finset.univ.filter (fun α : (aH i).root ↦ 0 < α.val (YH i))).image
      (fun α ↦ (α.val : aH i →ₗ[ℝ] ℝ).comp (cH i).symm.toLinearMap)
    let X_H i := X_E (E_sub i)
    let : ∀ i : J, Group (X_H i) := fun i ↦ inferInstanceAs (Group (X_E (E_sub i)))
    let : ∀ i : J, TopologicalSpace (X_H i) := fun i ↦ inferInstanceAs (TopologicalSpace (X_E (E_sub i)))
    let : ∀ i : J, IsTopologicalGroup (X_H i) := fun i ↦
      inferInstanceAs (IsTopologicalGroup (X_E (E_sub i)))
    let : ∀ i : J, T2Space (X_H i) := fun i ↦ inferInstanceAs (T2Space (X_E (E_sub i)))
    let : ∀ i : J, ConnectedSpace (X_H i) := fun i ↦ inferInstanceAs (ConnectedSpace (X_E (E_sub i)))
    let C_H (i : J) := C_E (E_sub i)
    let hC_H (i : J) := hC_E (E_sub i)
    let cover_H (i : J) := originalSplitBorelCoverRealization (H i) (T_H i)
      (B_alg_H i) (θ_H i) (aH i) (C_H i) (hC_H i) (YH i) (hBorel_H i)
    let F_T i := Fin (cover_H i).torusDimension → ℝ
    let F_KC i := Fin (cover_H i).compactDimension → ℝ
    let : ∀ i, CompleteSpace (F_T i) := fun i ↦ FiniteDimensional.complete ℝ _
    let : ∀ i, ChartedSpace (F_T i) (borelThetaIntersection (θ_H i) (B_H i)) := fun i ↦
      (cover_H i).torusChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_T i) ∞ (borelThetaIntersection (θ_H i) (B_H i)) := fun i ↦
      (cover_H i).torusGroup
    let : ∀ i, ChartedSpace (F_KC i) ((C_H i).preimage (K_H i)) := fun i ↦ (cover_H i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_KC i) ∞ ((C_H i).preimage (K_H i)) := fun i ↦ (cover_H i).compactGroup
    let : ∀ i, CompactSpace ((C_H i).preimage (K_H i)) := fun i ↦ (cover_H i).compact
    let : ∀ i, ConnectedSpace ((C_H i).preimage (K_H i)) := fun i ↦ (cover_H i).connected
    let hKProj_H i := (cover_H i).projectionSmooth
    let hneg_H i := (cover_H i).negatesCartan
    let φ_H i := (cover_H i).rootLieHom
    let ξ_H i := (cover_H i).rotation
    let hR_H i := (cover_H i).rootFamily
    let q i := (cover_H i).rootHom
    let hq i := (cover_H i).rootHomSmooth
    let hdq i := (cover_H i).rootHomDifferential
    have hex : ∀ i, ∃ τ : H i ⟶ H i, τ ≫ τ = 𝟙 (H i) ∧
        (∀ x : RP (H i), θ_H i x = x ≫ τ.hom.hom) ∧
        @IsCompact (points ℝ (H i).X.left ℂ) (complexPointsTopology (H i).X.left)
          {z | z ≫ τ.hom.hom = points.map ℝ (H i).X.left Complex.conjAe.toAlgHom z} :=
      fun i ↦ (hBorel_H i).compactRealForm
    choose ϑ_H hϑ_H hreal_H hc_H using hex
    let hθC_H i := (cover_H i).cartanInvolution
    let hRoot_H i := (cover_H i).algebraicRoots
    let EndH (i : J) := Matrix (Fin (Borel_H i).matrixDimension) (Fin (Borel_H i).matrixDimension) ℝ
    let : ∀ i, CompleteSpace (EndH i) := fun i ↦ FiniteDimensional.complete ℝ _
    let ρ_H i := (Borel_H i).faithfulRepresentation
    let hρ_H i := (Borel_H i).faithfulRepresentationSmooth
    let hρi_H i := (Borel_H i).faithfulRepresentationInjective
    let E_B := Fin ambient.borelDimension → ℝ
    let E_K := Fin ambient.compactDimension → ℝ
    let : ChartedSpace E_B B := ambient.borelChart
    let : LieGroup 𝓘(ℝ, E_B) ∞ B := ambient.borelGroup
    let : ChartedSpace E_K K := ambient.compactChart
    let : LieGroup 𝓘(ℝ, E_K) ∞ K := ambient.compactGroup
    let : CompactSpace K := ambient.compact
    let : CompleteSpace E_B := FiniteDimensional.complete ℝ _
    let : Finite ↥(B ⊓ K) := by
      have h := (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit
        θ B hCartan).1
      rw [compactCartanIntersection_eq] at h
      exact h
    let hθ := hs
    let hθi := hi
    let hθC := ambient.cartanInvolution
    let hneg := ambient.negatesCartan
    let EndA := Matrix (Fin ambient.matrixDimension) (Fin ambient.matrixDimension) ℝ
    let : CompleteSpace EndA := FiniteDimensional.complete ℝ _
    let ρ := ambient.faithfulRepresentation
    let hρ := ambient.faithfulRepresentationSmooth
    let hρi := ambient.faithfulRepresentationInjective
    let hρd := ambient.faithfulRepresentationDifferentialInjective
    let norm := ambient.normalization
    let ambientCoordinates := c.symm.trans norm.coordinates
    let pos := ambient.positiveCartan.comp
      ambientCoordinates.toAddEquiv.toAddMonoidHom.toMultiplicative
    have hposi : Function.Injective pos :=
      ambient.positiveCartanInjective.comp ambientCoordinates.injective
    have hpos (v : V) : pos (Multiplicative.ofAdd v) =
        lieGroupExp (I := Chart G) (c.symm v : Tangent G) := by
      change ambient.positiveCartan (Multiplicative.ofAdd (ambientCoordinates v)) = _
      rw [ambient.positiveCartanExp]
      exact congrArg (fun x : a ↦ lieGroupExp (I := Chart G) (x : Tangent G))
        (norm.coordinates.symm_apply_apply (c.symm v))
    let hB := norm.borelSmooth
    let hK := norm.compactSmooth
    let hBi := norm.borelDifferentialInjective
    let hBr := norm.borelTangentImage
    let m := norm.retraction
    let : ContractibleSpace m.ker := norm.kernelContractible
    let hm := norm.retractionContinuous
    let hret := norm.retractionFixesCartan
    obtain ⟨hℓ, hBLog⟩ := hLog E_B hB
    have hℓM (z : ↥(B ⊓ K)) : ℓ (Subgroup.inclusion inf_le_left z) = 1 :=
      originalBorel_logarithm_eq_one_on_finite inf_le_left ℓ z
    let b := norm.borelFactor
    let k := norm.compactFactor
    let hb := norm.borelFactorSmooth
    let hk := norm.compactFactorSmooth
    let hBK := norm.product
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let r₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
        (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let B' := subgroupSchemePoints G' B_alg' pt
    let K' := cartanFixedSubgroup θ'
    let ν' := ν.comp D.toLinearMap
    let I' := imaginaryParameterElement a' ν'
    let s' := lieGroupExp (I := Chart G') (I' : Tangent G')
    let L_alg' := algebraicRealPointCentralizer G' s'
    let L' := subgroupSchemePoints G' L_alg' pt
    let BL' := B'.comap L'.subtype
    let KL' := K'.comap L'.subtype
    let R₀' : Set a'.root := {α ∈ Δ'.support | (ν' (coroot α.val)).im = 0}
    let rₛ' := Relation.EqvGen.setoid (fun x y : R₀' ↦ x ≠ y ∧ (rootSystem a').pairing x y ≠ 0)
    let J' := Quotient rₛ'
    let E' (i : J') : Set R₀' := {x | Quotient.mk rₛ' x = i}
    let hT' := datum'.maximalTorus
    let hSplit' := datum'.splitTorus
    let : IsClosedImmersion T'.arrow.hom.hom.left := hT'.1
    let : IsAffine (T' : Grp (Over S)).X.left := isAffine_of_isAffineHom T'.arrow.hom.hom.left
    let : Smooth (T' : Grp (Over S)).X.hom := hSplit'.smooth
    let hB_alg' := isClosedSubgroupScheme_of_geometricBorel G' B_alg' datum'.borel
    let : IsClosedImmersion B_alg'.arrow.hom.hom.left := hB_alg'
    let : IsAffine (B_alg' : Grp (Over S)).X.left :=
      isAffine_of_isAffineHom B_alg'.arrow.hom.hom.left
    let : Smooth (B_alg' : Grp (Over S)).X.hom :=
      (smooth_geometricallyConnected_of_geometricBorel G' B_alg' datum'.borel).1
    let : GeometricallyConnected (B_alg' : Grp (Over S)).X.hom :=
      (smooth_geometricallyConnected_of_geometricBorel G' B_alg' datum'.borel).2
    let j' := Subobject.ofLE T' B_alg' datum'.torus_le_borel
    let hj' := Subobject.ofLE_arrow datum'.torus_le_borel
    obtain ⟨ϑ', hϑ', hreal', hc'⟩ := datum'.compactRealForm
    let hCartan' := datum'.cartanIntersection
    let ha' := datum'.torusImage
    let hY' := datum'.regular
    let ambient' := originalSimpleFactorBorelRealization G' T' B_alg' θ' a' Y' datum'
    let E_B' := Fin ambient'.borelDimension → ℝ
    let E_K' := Fin ambient'.compactDimension → ℝ
    let : ChartedSpace E_B' B' := ambient'.borelChart
    let : LieGroup 𝓘(ℝ, E_B') ∞ B' := ambient'.borelGroup
    let : ChartedSpace E_K' K' := ambient'.compactChart
    let : LieGroup 𝓘(ℝ, E_K') ∞ K' := ambient'.compactGroup
    let : CompactSpace K' := ambient'.compact
    let : CompleteSpace E_B' := FiniteDimensional.complete ℝ _
    let : Finite ↥(B' ⊓ K') := by
      have h := (compactCartanIntersection_finite_and_sq_eq_one G' T' hT'.1 hSplit'
        θ' B' hCartan').1
      rw [compactCartanIntersection_eq] at h
      exact h
    let hθ' := ambient'.involutionSmooth
    let hθi' := ambient'.inverseInvolutionSmooth
    let hθC' := ambient'.cartanInvolution
    let hneg' := ambient'.negatesCartan
    let φ' := ambient'.rootLieHom
    let p' := ambient'.rootHom
    let hp' := ambient'.rootHomSmooth
    let hdp' := ambient'.rootHomDifferential
    let hφ' := ambient'.rootLieHomNonzero
    let hφE' := ambient'.upperWeight
    let hφτ' := ambient'.rootInvolution
    let EndA' := Matrix (Fin ambient'.matrixDimension) (Fin ambient'.matrixDimension) ℝ
    let : CompleteSpace EndA' := FiniteDimensional.complete ℝ _
    let ρ' := ambient'.faithfulRepresentation
    let hρ' := ambient'.faithfulRepresentationSmooth
    let hρi' := ambient'.faithfulRepresentationInjective
    let hρd' := ambient'.faithfulRepresentationDifferentialInjective
    let norm' := ambient'.normalization
    let changeCoordinates := c'.symm.trans norm'.coordinates
    let pos' := ambient'.positiveCartan.comp
      changeCoordinates.toAddEquiv.toAddMonoidHom.toMultiplicative
    have hposi' : Function.Injective pos' :=
      ambient'.positiveCartanInjective.comp changeCoordinates.injective
    have hpos' (v : V') : pos' (Multiplicative.ofAdd v) =
        lieGroupExp (I := Chart G') (c'.symm v : Tangent G') := by
      change ambient'.positiveCartan (Multiplicative.ofAdd (changeCoordinates v)) = _
      rw [ambient'.positiveCartanExp]
      exact congrArg (fun x : a' ↦ lieGroupExp (I := Chart G') (x : Tangent G'))
        (norm'.coordinates.symm_apply_apply (c'.symm v))
    let hB' := norm'.borelSmooth
    let hK' := norm'.compactSmooth
    let hBi' := norm'.borelDifferentialInjective
    let hBr' := norm'.borelTangentImage
    let m' := norm'.retraction
    let : ContractibleSpace m'.ker := norm'.kernelContractible
    let hm' := norm'.retractionContinuous
    let hret' := norm'.retractionFixesCartan
    obtain ⟨hℓ', hBLog'⟩ := hLog' E_B' hB'
    have hℓM' (z : ↥(B' ⊓ K')) : ℓ' (Subgroup.inclusion inf_le_left z) = 1 :=
      originalBorel_logarithm_eq_one_on_finite inf_le_left ℓ' z
    let b' := norm'.borelFactor
    let k' := norm'.compactFactor
    let hb' := norm'.borelFactorSmooth
    let hk' := norm'.compactFactorSmooth
    let hBK' := norm'.product
    let includeRoots' : R₀' ↪ Δ'.support :=
      { toFun := fun x ↦ ⟨x.val, x.property.1⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun x : Δ'.support ↦ x.val) h) }
    let E_sub' (i : J') := retainedDynkinComponentSubdiagram includeRoots' i
    let H' i := G'_E (E_sub' i)
    let : ∀ i, IsAffine (H' i).X.left := fun i ↦ linear.geometry.affine (E_sub' i)
    let : ∀ i, Smooth (H' i).X.hom := fun i ↦ linear.geometry.smooth (E_sub' i)
    let : ∀ i, GeometricallyConnected (H' i).X.hom := fun i ↦ linear.geometry.geometricallyConnected (E_sub' i)
    let : ∀ i, IsKilling ℝ (Tangent (H' i)) := fun i ↦ linear.geometry.killing (E_sub' i)
    let : ∀ i, IsSimple ℝ (Tangent (H' i)) := fun i ↦ linear.geometry.simple (E_sub' i)
    let : ∀ i, ConnectedSpace (RP (H' i)) := fun i ↦ linear.connected (E_sub' i)
    let geo_H' i := linear.geometry.based (E_sub' i)
    let T_H' i := (geo_H' i).torus
    let B_alg_H' i := (geo_H' i).borel
    let θ_H' i := (geo_H' i).involution
    let aH' i := (geo_H' i).cartan
    let : ∀ i, (aH' i).IsCartanSubalgebra := fun i ↦ (geo_H' i).isCartan
    let : ∀ i, IsTriangularizable ℝ (aH' i) (Tangent (H' i)) := fun i ↦ (geo_H' i).triangularizable
    let ΔH' i := (geo_H' i).base
    run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Constructing the associated factor bases"
    obtain ⟨eH', hpair'⟩ := realizedRetainedFactorBases linear includeRoots'
    let YH' i := (geo_H' i).direction
    let hYH' i := (geo_H' i).directionPositive
    let hH' i := linear.simplyConnected (E_sub' i)
    let hBorel_H' i := (geo_H' i).borelDatum
    let hT_H' i := (hBorel_H' i).maximalTorus.1
    let hSplit_H' i := (hBorel_H' i).splitTorus
    let hCartan_H' i := (hBorel_H' i).cartanIntersection
    let B_H' i := subgroupSchemePoints (H' i) (B_alg_H' i) pt
    let K_H' i := cartanFixedSubgroup (θ_H' i)
    let : ∀ i, IsAffine (T_H' i : Grp (Over S)).X.left := fun i ↦
      let : IsClosedImmersion (T_H' i).arrow.hom.hom.left := hT_H' i
      isAffine_of_isAffineHom (T_H' i).arrow.hom.hom.left
    let : ∀ i, Smooth (T_H' i : Grp (Over S)).X.hom := fun i ↦ (hSplit_H' i).smooth
    let A_H' i := Model (T_H' i : Grp (Over S))
    let Borel_H' i := originalSimpleFactorBorelRealization (H' i) (T_H' i)
      (B_alg_H' i) (θ_H' i) (aH' i) (YH' i) (hBorel_H' i)
    let F_B' i := Fin (Borel_H' i).borelDimension → ℝ
    let F_K' i := Fin (Borel_H' i).compactDimension → ℝ
    let : ∀ i, ChartedSpace (F_B' i) (B_H' i) := fun i ↦ (Borel_H' i).borelChart
    let : ∀ i, ChartedSpace (F_K' i) (K_H' i) := fun i ↦ (Borel_H' i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_B' i) ∞ (B_H' i) := fun i ↦ (Borel_H' i).borelGroup
    let : ∀ i, LieGroup 𝓘(ℝ, F_K' i) ∞ (K_H' i) := fun i ↦ (Borel_H' i).compactGroup
    let : ∀ i, CompactSpace (K_H' i) := fun i ↦ (Borel_H' i).compact
    let : ∀ i, CompleteSpace (F_B' i) := fun i ↦ FiniteDimensional.complete ℝ _
    let norm_H' i := (Borel_H' i).normalization
    let hθ_H' i := (Borel_H' i).involutionSmooth
    let hθi_H' i := (Borel_H' i).inverseInvolutionSmooth
    let hTor' i := (hBorel_H' i).torusImage
    let cH' i := (norm_H' i).coordinates
    let hBH' i := (norm_H' i).borelSmooth
    let hBHi' i := (norm_H' i).borelDifferentialInjective
    let hBHr' i := (norm_H' i).borelTangentImage
    let hcen' i := (norm_H' i).centerFinite
    let hcentK' i := (norm_H' i).center_le_compact
    let m_H' i := (norm_H' i).retraction
    let : ∀ i, SimplyConnectedSpace (m_H' i).ker := fun i ↦ (norm_H' i).kernelSimplyConnected
    let : ∀ i, LocallyPathConnectedSpace (m_H' i).ker := fun i ↦
      (norm_H' i).kernelLocallyPathConnected
    let hm_H' i := (norm_H' i).retractionContinuous
    let hret_H' i := (norm_H' i).retractionFixesCartan
    let bH' i := (norm_H' i).borelFactor
    let kH' i := (norm_H' i).compactFactor
    let hbH' i := (norm_H' i).borelFactorSmooth
    let hkH' i := (norm_H' i).compactFactorSmooth
    let hBK_H' i := (norm_H' i).product
    let ℓH' i := (norm_H' i).logarithm
    let hℓH' i := (norm_H' i).logarithmSmooth
    let hBHLog' i := (norm_H' i).logarithmDifferential
    let hsurj_H' i := (norm_H' i).logarithmDifferentialSurjective
    let htrace_H' i := (norm_H' i).logarithmTrace
    let hGeom' i := (norm_H' i).geometric
    let rH' (i : J') := (Finset.univ.filter (fun α : (aH' i).root ↦ 0 < α.val (YH' i))).image
      (fun α ↦ (α.val : aH' i →ₗ[ℝ] ℝ).comp (cH' i).symm.toLinearMap)
    let ψ' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootLieHom α.val
    let q' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootHom α.val
    let hψ' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootLieHomNonzero α.val
    let hψE' (i : J') (α : (ΔH' i).support) := (Borel_H' i).upperRoot α.val
    let hψF' (i : J') (α : (ΔH' i).support) := (Borel_H' i).lowerRoot α.val
    let hψτ' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootInvolution α.val
    let hq' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootHomSmooth α.val
    let hdq' (i : J') (α : (ΔH' i).support) := (Borel_H' i).rootHomDifferential α.val
    let Z' := (imaginaryLeviCenterCartan a' ν').map c'.toLinearMap
    let νV' := ν'.comp c'.symm.toLinearMap
    let roots₀' := (Finset.univ.filter (fun α : a'.root ↦ 0 < α.val Y' ∧ (ν' (coroot α.val)).im = 0)).image
        (fun α ↦ (α.val : a' →ₗ[ℝ] ℝ).comp c'.symm.toLinearMap)
    have hkD (α : a'.root) : 0 < kD α := by
      rw [hScaleD]
      split <;> norm_num
    have hEqualScale := (associatedCartan_scaled_pairing
      (rootSystem a) (rootSystem a') rootMatch D.toLinearMap kD lD hD hDr).1
    have hlD (α : a'.root) : lD α ≠ 0 := by
      rw [hEqualScale α]
      exact (hkD α).ne'
    let H_ref i := Gℓ_E (E_sub i)
    let : ∀ i, IsAffine (H_ref i).X.left := fun i ↦ reference.geometry.affine (E_sub i)
    let : ∀ i, Smooth (H_ref i).X.hom := fun i ↦ reference.geometry.smooth (E_sub i)
    let : ∀ i, GeometricallyConnected (H_ref i).X.hom := fun i ↦
      reference.geometry.geometricallyConnected (E_sub i)
    let : ∀ i, IsKilling ℝ (Tangent (H_ref i)) := fun i ↦ reference.geometry.killing (E_sub i)
    let geo_ref i := reference.geometry.based (E_sub i)
    let T_ref i := (geo_ref i).torus
    let B_ref i := (geo_ref i).borel
    let θ_ref i := (geo_ref i).involution
    let a_ref i := (geo_ref i).cartan
    let : ∀ i, (a_ref i).IsCartanSubalgebra := fun i ↦ (geo_ref i).isCartan
    let : ∀ i, IsTriangularizable ℝ (a_ref i) (Tangent (H_ref i)) := fun i ↦ (geo_ref i).triangularizable
    let Y_ref i := (geo_ref i).direction
    let : ∀ i, IsAffine (T_ref i : Grp (Over S)).X.left := fun i ↦
      let : IsClosedImmersion (T_ref i).arrow.hom.hom.left := (geo_ref i).borelDatum.maximalTorus.1
      isAffine_of_isAffineHom (T_ref i).arrow.hom.hom.left
    let : ∀ i, Smooth (T_ref i : Grp (Over S)).X.hom := fun i ↦ (geo_ref i).borelDatum.splitTorus.smooth
    let Borel_ref i := originalSimpleFactorBorelRealization (H_ref i) (T_ref i)
      (B_ref i) (θ_ref i) (a_ref i) (Y_ref i) (geo_ref i).borelDatum
    let B_refPoints i := subgroupSchemePoints (H_ref i) (B_ref i) pt
    let K_ref i := cartanFixedSubgroup (θ_ref i)
    let F_Bref i := Fin (Borel_ref i).borelDimension → ℝ
    let F_Kref i := Fin (Borel_ref i).compactDimension → ℝ
    let : ∀ i, ChartedSpace (F_Bref i) (B_refPoints i) := fun i ↦ (Borel_ref i).borelChart
    let : ∀ i, ChartedSpace (F_Kref i) (K_ref i) := fun i ↦ (Borel_ref i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_Bref i) ∞ (B_refPoints i) := fun i ↦ (Borel_ref i).borelGroup
    let : ∀ i, LieGroup 𝓘(ℝ, F_Kref i) ∞ (K_ref i) := fun i ↦ (Borel_ref i).compactGroup
    let : ∀ i, IsSimple ℝ (Tangent (H_ref i)) := fun i ↦ reference.geometry.simple (E_sub i)
    let norm_ref i := (Borel_ref i).normalization
    let c_ref i := (norm_ref i).coordinates
    let m_ref i := (norm_ref i).retraction
    let ℓ_ref i := (norm_ref i).logarithm
    let hGeom_ref i := (norm_ref i).geometric
    let Δ_ref i := (geo_ref i).base
    let v_ref i := reference.vertices (E_sub i)
    let Aref i := Model (T_ref i : Grp (Over S))
    let q_ref (i : J) (x : (ΔH i).support) : ℝ :=
        if (rootSystem (aH i)).IsG2 ∨ ∀ β,
          ((rootSystem (aH i)).posRootForm ℤ).rootLength β ≤
            ((rootSystem (aH i)).posRootForm ℤ).rootLength x then 2 else 1
    let D_ref_raw (i : J) : a_ref i →ₗ[ℝ] aH i :=
      reference.associatedCartanMap (E_sub i)
    run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Applying the indexed simple-coroot identity"
    have hRefCoroot (i : J) (x : (ΔH i).support) :
        D_ref_raw i ((rootSystem (a_ref i)).coroot (v_ref i x)) =
          q_ref i x • (rootSystem (aH i)).coroot x := by
      set_option backward.isDefEq.respectTransparency true in
      with_reducible exact indexed_associatedCartanMap_coroot reference (E_sub i) x
    let D_ref i := (cH i).toLinearMap.comp ((D_ref_raw i).comp (c_ref i).symm.toLinearMap)
    let r_ref (i : J) := (Finset.univ.filter (fun α : (a_ref i).root ↦ 0 < α.val (Y_ref i))).image
        (fun α ↦ (α.val : a_ref i →ₗ[ℝ] ℝ).comp (c_ref i).symm.toLinearMap)
    let S_ref (i : J) : Set (Aref i →ₗ[ℝ] ℂ) :=
        {z | SphericalPrincipalSeriesUnitarizable (F := Model (H_ref i))
          (subgroupSchemePoints (H_ref i) (B_ref i) pt) (cartanFixedSubgroup (θ_ref i))
          (m_ref i) (ℓ_ref i) (r_ref i) z}
    let D₀ := c'.symm.trans (D.trans c)
    let covered (i : J) : Prop := ∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
        ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
          ((rootSystem a).posRootForm ℤ).rootLength ((eH i).symm α).val.val
    let S' (j : J') : Set (A_H' j →ₗ[ℝ] ℂ) :=
        {z | SphericalPrincipalSeriesUnitarizable (F := Model (H' j))
          (B_H' j) (K_H' j) (m_H' j) (ℓH' j) (rH' j) z}
    let hRfull (i : J) : IsNormalizedRootFamily (IG := Chart (H i))
        (IK := 𝓘(ℝ, F_KC i)) (IA := 𝓘(ℝ, F_T i))
        (C_H i) (B_H i) (K_H i) (B_H i ⊓ K_H i)
        (θ_H i) (hθ_H i) (hθi_H i) (aH i) (φ_H i) (ξ_H i) :=
          (compactCartanIntersection_eq (θ_H i) (B_H i)) ▸ hR_H i
    let Lhat := C.preimage L
    let BLhat := (preimageCover C L).preimage BL
    let KLhat := (preimageCover C L).preimage KL
    let p_L := C.proj.subgroupComap L
    let hcov := preimage_proj_isCoveringMap C L hC
    let κ_L := κ.comp (Lhat.subtype.subgroupComap (C.preimage K))
    let δ_L := κ_L.comp (Subgroup.inclusion (show BLhat ⊓ KLhat ≤ KLhat from inf_le_right))
    let ℓ_L := ℓ.comp ((C.proj.comp Lhat.subtype).subgroupComap B)
    let κ_L' := κ'.comp (L'.subtype.subgroupComap K')
    let δ_L' := κ_L'.comp (Subgroup.inclusion (show BL' ⊓ KL' ≤ KL' from inf_le_right))
    let ℓ_L' := ℓ'.comp (L'.subtype.subgroupComap B')
    obtain ⟨hdom', hcenter, hparameter, f, M, hf, _, hfib⟩ :=
      associatedImaginaryLevi_components_and_center a a' Δ Δ' D rootMatch hBase
        kD lD hkD hlD hD hDr c c' ν hdom
    let matchComponent : J ≃ J' := M.symm
    have hfiber (i : J) :
        ∃ f : E' (matchComponent i) ≃ E i, ∀ α, (f α).val.val = rootMatch α.val.val := by
      obtain ⟨F, hF⟩ := hfib i
      exact ⟨F, fun α ↦ (congrArg Subtype.val (hF α)).trans (hf α.val)⟩
    let : Finite J := Finite.of_surjective (Quotient.mk rₛ) Quotient.exists_rep
    let : Fintype J := Fintype.ofFinite J
    let (i : J) : Nonempty (aH i).root :=
      Nonempty.map (fun x : E i ↦ (eH i x).val)
        (quotientComponent_nonempty_and_connected
          (fun x y : R₀ ↦ x ≠ y ∧ (rootSystem a).pairing x y ≠ 0) i).1
    let (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
      have h := (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i)
        (hT_H i) (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
      rw [compactCartanIntersection_eq] at h
      exact h
    let (i : J) : Finite ((C_H i).preimage (B_H i ⊓ K_H i)) :=
      finite_preimage_of_finite (C_H i) (B_H i ⊓ K_H i)
    let (i : J) : DiscreteTopology ((C_H i).preimage (B_H i ⊓ K_H i)) :=
      Finite.instDiscreteTopology
    let b₀ i := (ΔH i).toCoweightBasis.map (cH i)
    let b₁ j := (ΔH' j).toCoweightBasis.map (cH' j)
    let coveringCoroot (i : J) (x : (ΔH i).support) := c (coroot ((eH i).symm x).val.val.val)
    let linearCoroot (j : J') (x : (ΔH' j).support) := c' (coroot ((eH' j).symm x).val.val.val)
    have h83a' : ∀ (n' : ℕ) [ChartedSpace (Fin n' → ℝ) L'] [LieGroup 𝓘(ℝ, Fin n' → ℝ) ∞ L']
        (m_L' : BL' →* ↥(BL' ⊓ KL')), Continuous m_L' →
        (∀ z, m_L' (Subgroup.inclusion inf_le_left z) = z) →
        (U_G' ↔ normalizedPrincipalSeriesUnitarizable (F := Fin n' → ℝ)
          BL' KL' m_L' ℓ_L' δ_L' roots₀' (νV.comp D₀.toLinearMap) κ_L') := by
      intro n' _ _ m_L' hm_L' hret_L'
      rw [hparameter]
      exact h83a n' m_L' hm_L' hret_L'
    have hCoveredRoot (i : J) (hi : covered i) :
        ∃ x : E i, (rootSystem a).IsG2 ∨
          ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
            ((rootSystem a).posRootForm ℤ).rootLength x.val.val := by
      obtain ⟨α, hα⟩ := hi
      exact ⟨(eH i).symm α, hα⟩
    run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Applying the ambient comparison"
    prop81_step "ambient-comparison"
      refine originalLevis_ambientUnitary_iff_of_algebraicLevi_conclusions
        (F := fun i ↦ Model (H i)) (EK := F_K) (ET := F_T) (EC := F_KC) (Y := X_H)
        C B L θ hC B_H K_H m_H hm_H hret_H ℓ ℓH r₀ rH νV Z κ
        C_H hC_H θ_H (fun _ ↦ rfl) hθ_H hθi_H aH φ_H ξ_H hRfull
        B' K' L' ℓ' κ' roots₀' b₀ b₁ coveringCoroot linearCoroot covered matchComponent D₀ Z' hcenter
        S' D_ref S_ref U_G U_G' ?_ ?_ h82a h83a' ?_ ?_
    · prop81_step "cover-ambient"
        have hCoverAmbient := originalAlgebraicLevi_equation82b
          (E_B := E_B) (E_K := E_K) (E_T := E_T) (E_KC := E_KC)
          (V := V) (U := U) (X := X) (EndA := EndA)
          G C hC B_alg T hB_alg hT hSplit j hj
            ϑ hϑ θ hreal hc hθ hθi hθC a hneg c ν Δ hdom Y hY hYsimple φ p hp hdp
            ρ hρ hρi hρd pos hposi hpos hCartan ha hB hK hBi hBr m hm hret ℓ hℓ hℓM hBLog
            b k hb hk hBK ξ hR κ hκ hgenκ hirrκ hκlevel hκend eT heT χ hχ hχd cT hcTd
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Applying (8.2)(b) to the covering factors"
      prop81_step "cover-geometry"
        note_checked_application hCoverGeometry := hCoverAmbient [
          H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          T_H, hT_H, hSplit_H, θ_H, hθ_H, hθi_H, B_H, hCartan_H,
          aH, inferInstance, inferInstance, ΔH, eH, YH, hYH, hH, hcen, hpair, hTor]
      prop81_step "cover-borel"
        note_checked_application hCoverFactors := hCoverGeometry [
          F_B, F_K, A_H,
          inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          cH, hBH, hBHi, hBHr, hcentK, m_H, inferInstance, inferInstance, hm_H, hret_H,
          bH, kH, hbH, hkH, hBK_H, ℓH, hℓH, hBHLog, hsurj_H, htrace_H]
      prop81_step "cover-root-data"
        note_checked_application hCoverClaim := hCoverFactors [
          X_H, F_T, F_KC, EndH,
          inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          C_H, hC_H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          hKProj_H, hneg_H, φ_H, ξ_H, hR_H, q, hq, hdq, ϑ_H, hϑ_H, hreal_H, hc_H, hθC_H, hRoot_H, ρ_H, hρ_H, hρi_H]
      prop81_step "cover-unpack"
        obtain ⟨n, cL, lL, m_L, u, hu, eB, eK, d, hd, _, hcases, h82⟩ := hCoverClaim
      prop81_step "cover-conclusion"
        run_tac do
          let goal ← Lean.Elab.Tactic.getMainGoal
          Lean.instantiateMVarDeclMVars goal
          goal.withContext do
            let env ← Lean.getEnv
            let context ← Lean.getLCtx
            let mut claim ← goal.getType
            let mut constructors : Array Lean.Expr := #[]
            for name in #["n", "cL", "lL", "m_L", "u", "hu", "eB", "eK", "d"] do
              let target ← Lean.Meta.whnf claim
              if !target.isAppOfArity ``Exists 2 then
                throwError "expected an existential before {name}"
              let .const _ levels := target.getAppFn | throwError "expected Exists"
              let args := target.getAppArgs
              let type := args[0]!
              let predicate := args[1]!
              let witness := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple name)).toExpr
              let witnessType ← Lean.Meta.inferType witness
              match Lean.Kernel.isDefEq env context witnessType type with
              | .ok true => pure ()
              | .ok false => throwError "the witness {name} has the wrong type"
              | .error e => throwError "kernel check for {name}: {e.toMessageData (← Lean.getOptions)}"
              constructors := constructors.push (Lean.mkApp3 (Lean.mkConst ``Exists.intro levels) type predicate witness)
              claim := Lean.mkApp predicate witness
            let conjunction ← Lean.Meta.whnf claim
            unless conjunction.isAppOfArity ``And 2 do throwError "expected covering coordinates"
            let args := conjunction.getAppArgs
            let coordinates := args[0]!
            let other := args[1]!
            let coverConditions ← Lean.Meta.whnf other
            unless coverConditions.isAppOfArity ``And 2 do throwError "expected covering cases"
            let args := coverConditions.getAppArgs
            let cases := args[0]!
            let criterion := args[1]!
            let coordinateProof ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar coordinates
            let casesProof ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar cases
            let criterionProof ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar criterion
            let pair := Lean.mkApp4 (Lean.mkConst ``And.intro) cases criterion casesProof criterionProof
            let part := Lean.mkApp4 (Lean.mkConst ``And.intro) coordinates other coordinateProof pair
            goal.assign (constructors.foldr (fun ctor proof => Lean.mkApp ctor proof) part)
            Lean.Elab.Tactic.replaceMainGoal [coordinateProof.mvarId!, casesProof.mvarId!, criterionProof.mvarId!]
        · intro i x
          set_option backward.isDefEq.respectTransparency true in
          with_reducible
            exact (congrArg (fun y : A_H i ↦ d i y)
              (mappedCoweight_apply (ΔH i) (cH i) x)).trans (hd i x)
        · close_checked_with hcases
        · close_checked_with h82
    · prop81_step "associated-ambient"
        have hLinearAmbient := originalAlgebraicLinearLevi_equation83b
          (E_B := E_B') (E_K := E_K') (V := V') (EndA := EndA')
          G' B_alg' T' hB_alg' hT' hSplit' j' hj'
            ϑ' hϑ' θ' hreal' hc' hθ' hθi' hθC' a' hneg' c' ν' Δ' hdom' Y' hY' hYsimple' φ' p' hp' hdp'
            ρ' hρ' hρi' hρd' pos' hposi' hpos' hCartan' ha' hB' hK' hBi' hBr' m' hm' hret' ℓ' hℓ' hℓM' hBLog'
            b' k' hb' hk' hBK' hφ' hφE' hφτ' κ' hκ'
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Applying (8.3)(b) to the associated factors"
      prop81_step "associated-geometry"
        note_checked_application hLinearFactorGeometry := hLinearAmbient [
          H', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          T_H', hT_H', hSplit_H', θ_H', hθ_H', hθi_H', B_H', hCartan_H',
          aH', inferInstance, inferInstance, ΔH', eH', YH', hYH', hH', hcen', hpair', hTor']
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Specializing the associated Borel normalization"
      prop81_step "associated-borel"
        note_checked_application hLinearFactorBorels := hLinearFactorGeometry [
          F_B', F_K', A_H',
          inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          cH', hBH', hBHi', hBHr', hcentK', m_H', inferInstance, inferInstance, hm_H', hret_H',
          bH', kH', hbH', hkH', hBK_H', ℓH', hℓH', hBHLog', hsurj_H', htrace_H']
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Specializing the associated simple-root homomorphisms"
      prop81_step "associated-root-maps"
        have hLinearRootMaps := hLinearFactorBorels ψ' q'
      prop81_step "associated-root-weights"
        set_option backward.isDefEq.respectTransparency true in
        have hLinearRootWeights := hLinearRootMaps
          (by
            intro i α
            with_reducible exact hψ' i α)
          (by
            intro i α
            with_reducible exact hψE' i α)
          (by
            intro i α
            let weight : Weight ℝ (aH' i) (Tangent (H' i)) := α.val.val
            change ψ' i α sl2F ∈ rootSpace (aH' i) (↑(-weight) : aH' i → ℝ)
            exact (congrArg (fun w : aH' i → ℝ ↦ ψ' i α sl2F ∈ rootSpace (aH' i) w)
              (LieModule.Weight.coe_neg (α := weight))).mpr (hψF' i α))
      prop81_step "associated-root-intertwining"
        set_option backward.isDefEq.respectTransparency true in
        have hLinearConclusion := hLinearRootWeights
          (by
            intro i α x
            with_reducible exact hψτ' i α x)
          (by
            intro i α
            with_reducible exact hq' i α)
          (by
            intro i α x
            with_reducible exact hdq' i α x)
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Unpacking (8.3)(b)"
      prop81_step "associated-factor-criterion"
        obtain ⟨n, cL, lL, m_L, _, _, d, hm_L, hret_L, hd, _, _, _, _, h83⟩ := hLinearConclusion
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Preparing the associated Levi premise"
      prop81_step "associated-witnesses"
        refine ⟨n, cL, lL, m_L, d, hm_L, hret_L, ?_, ?_⟩
      · run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Comparing the associated coroot coordinates"
        prop81_step "associated-coordinates"
          intro i x
          set_option backward.isDefEq.respectTransparency true in
          with_reducible
            exact (congrArg (fun y : A_H' i ↦ d i y)
              (mappedCoweight_apply (ΔH' i) (cH' i) x)).trans (hd i x)
      · run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Transporting the associated Levi parameter"
        prop81_step "associated-parameter"
          transport_checked_parameter hparameter using h83
    · intro d d' hd hd'
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Preparing both component comparisons"
      prop81_step "matched-vertices-data"
        refine forall_and.mp ?_
        intro i
        let j := matchComponent i
        note_checked_application matchedFiber := hfiber [i]
        obtain ⟨F, hF⟩ := matchedFiber
        let P := rootSystem a
        let Q := rootSystem (aH i)
        let s : (ΔH i).support ↪ Δ.support :=
          { toFun := fun x ↦ ⟨((eH i).symm x).val.val, ((eH i).symm x).val.property.1⟩
            inj' := fun _ _ h ↦ (eH i).symm.injective
              (Subtype.ext (Subtype.ext (congrArg (fun y : Δ.support ↦ y.val) h))) }
        let w (x : (ΔH i).support) := F.symm ((eH i).symm x)
        let v (x : (ΔH i).support) := (w x).val.val
        let u := (eH i).symm.trans (F.symm.trans (eH' j))
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Comparing the matched vertices"
      prop81_step "matched-vertices"
        have hv (x : (ΔH i).support) : rootMatch (v x) = (s x).val := by
          have hRoundTrip : F (w x) = ((eH i).symm x : E i) :=
            F.apply_symm_apply ((eH i).symm x)
          have hImage : (F (w x)).val.val = (s x).val :=
            congrArg (fun y : E i ↦ y.val.val) hRoundTrip
          exact (hF (w x)).symm.trans hImage
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Comparing the integral Cartan pairings"
      prop81_step "cover-pairing"
        have hq (x y : (ΔH i).support) : Q.pairingIn ℤ x y = P.pairingIn ℤ (s x) (s y) := by
          apply Int.cast_injective (α := ℝ)
          change algebraMap ℤ ℝ (Q.pairingIn ℤ x y) = algebraMap ℤ ℝ (P.pairingIn ℤ (s x) (s y))
          have he := congrArg₂ (fun x y : (ΔH i).support ↦ Q.pairing x y)
            ((eH i).apply_symm_apply x).symm ((eH i).apply_symm_apply y).symm
          let x₀ : E i := (eH i).symm x
          let y₀ : E i := (eH i).symm y
          note_checked_application hMatched := hpair [i, x₀, y₀]
          have hLeft := Q.algebraMap_pairingIn ℤ x y
          have hRight := P.algebraMap_pairingIn ℤ (s x) (s y)
          run_tac do
            let goal ← Lean.Elab.Tactic.getMainGoal
            Lean.instantiateMVarDeclMVars goal
            goal.withContext do
              let fact (name : String) : Lean.MetaM Lean.Expr := do
                return (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple name)).toExpr
              let hLeft ← fact "hLeft"
              let hRight ← fact "hRight"
              let he ← fact "he"
              let hMatched ← fact "hMatched"
              let eqType ← Lean.Meta.whnf (← Lean.Meta.inferType hLeft)
              let some (type, left, middle) := eqType.eq? | throwError "expected left equality"
              let .const _ levels := eqType.getAppFn | throwError "expected Eq"
              let some (_, _, right) := (← Lean.Meta.whnf (← Lean.Meta.inferType he)).eq? | throwError "expected vertex equality"
              let some (_, _, pair) := (← Lean.Meta.whnf (← Lean.Meta.inferType hMatched)).eq? | throwError "expected matched equality"
              let some (_, last, _) := (← Lean.Meta.whnf (← Lean.Meta.inferType hRight)).eq? | throwError "expected right equality"
              let trans := Lean.mkConst ``Eq.trans levels
              let p := Lean.mkAppN trans #[type, left, middle, right, hLeft, he]
              let p := Lean.mkAppN trans #[type, left, right, pair, p, hMatched]
              let q := Lean.mkApp4 (Lean.mkConst ``Eq.symm levels) type last pair hRight
              let p := Lean.mkAppN trans #[type, left, pair, last, p, q]
              let type ← prop81KernelType p
              match Lean.Kernel.isDefEq (← Lean.getEnv) (← Lean.getLCtx) type (← goal.getType) with
              | .ok true =>
                goal.assign p
                Lean.Elab.Tactic.replaceMainGoal []
              | .ok false => throwError "Cartan pairing argument has a different conclusion"
              | .error e => throwError "kernel equality check failed: {e.toMessageData (← Lean.getOptions)}"
      prop81_step "associated-pairing"
        have hq' (x y : (ΔH i).support) :
            (rootSystem (aH' j)).pairing (u x) (u y) = (rootSystem a').pairing (v x) (v y) := by
          note_checked_application hPairing := hpair' [j, (w x), (w y)]
          close_checked_with hPairing
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Comparing the covering component coroots"
      prop81_step "cover-coroots"
        have hdu (x : (ΔH i).support) : d i (cH i (Q.coroot x)) = c (P.coroot (s x)) := by
          have hm := mappedCoweight_apply (ΔH i) (cH i) x
          have hx := congrArg (fun y : A_H i ↦ d i y) hm.symm
          note_checked_application hy := hd [i, x]
          close_checked_trans hx then hy
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Comparing the associated component coroots"
      prop81_step "associated-coroots"
        have hdv (x : (ΔH i).support) :
            d' j (cH' j ((rootSystem (aH' j)).coroot (u x))) = c' ((rootSystem a').coroot (v x)) := by
          prop81_step "associated-inverse"
            run_tac do
              let goal ← Lean.Elab.Tactic.getMainGoal
              Lean.instantiateMVarDeclMVars goal
              goal.withContext do
                let eqv := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "eH'")).toExpr
                let component := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "j")).toExpr
                let vertex := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "x")).toExpr
                let w := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "w")).toExpr
                let eqv := Lean.mkApp eqv component
                let value := Lean.mkApp w vertex
                let type ← Lean.Meta.whnf (← Lean.Meta.inferType eqv)
                unless type.isAppOfArity (Lean.Name.mkSimple "Equiv") 2 do throwError "expected the component equivalence"
                let args := type.getAppArgs
                let .const _ levels := type.getAppFn | throwError "expected Equiv"
                let proof := Lean.mkAppN (Lean.mkConst (Lean.Name.str (Lean.Name.mkSimple "Equiv") "symm_apply_apply") levels) #[args[0]!, args[1]!, eqv, value]
                let verified ← prop81KernelType proof
                let (_, next) ← goal.note (Lean.Name.mkSimple "huInv") proof (some verified)
                Lean.Elab.Tactic.replaceMainGoal [next]
          prop81_step "associated-basis"
            have hm := mappedCoweight_apply (ΔH' j) (cH' j) (u x)
          prop81_step "associated-basis-image"
            have hx := congrArg (fun y : A_H' j ↦ d' j y) hm.symm
          prop81_step "associated-coordinate"
            note_checked_application hy := hd' [j, (u x)]
          prop81_step "associated-vertex-image"
            have hz := congrArg (fun y : E' j ↦ c' (coroot y.val.val.val)) huInv
          run_tac do
            let goal ← Lean.Elab.Tactic.getMainGoal
            Lean.instantiateMVarDeclMVars goal
            goal.withContext do
              let p := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "hx")).toExpr
              let q := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "hy")).toExpr
              let r := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "hz")).toExpr
              let ty ← Lean.Meta.whnf (← Lean.Meta.inferType p)
              let some (type, left, middle) := ty.eq? | throwError "expected equality"
              let some (_, _, other) := (← Lean.Meta.whnf (← Lean.Meta.inferType q)).eq? | throwError "expected equality"
              let some (_, _, right) := (← Lean.Meta.whnf (← Lean.Meta.inferType r)).eq? | throwError "expected equality"
              let .const _ levels := ty.getAppFn | throwError "expected Eq"
              let compose := Lean.mkConst ``Eq.trans levels
              let p := Lean.mkAppN compose #[type, left, middle, other, p, q]
              let proof := Lean.mkAppN compose #[type, left, other, right, p, r]
              let result ← prop81KernelType proof
              match Lean.Kernel.isDefEq (← Lean.getEnv) (← Lean.getLCtx) result (← goal.getType) with
              | .ok true => goal.assign proof; Lean.Elab.Tactic.replaceMainGoal []
              | .ok false => throwError "the coroot equality has a different conclusion"
              | .error e => throwError "kernel equality check failed: {e.toMessageData (← Lean.getOptions)}"
      prop81_step "coroot-multipliers"
        have hs (x : (ΔH i).support) :
            kD (v x) = (if P.IsG2 ∨ ∀ β, (P.posRootForm ℤ).rootLength β ≤
              (P.posRootForm ℤ).rootLength (s x) then 2 else 1) := by
          let multiplier (α : a.root) : ℝ :=
            if P.IsG2 ∨ ∀ β, (P.posRootForm ℤ).rootLength β ≤
              (P.posRootForm ℤ).rootLength α then 2 else 1
          note_checked_application hScale := hScaleD [(v x)]
          note_checked_application hMatch := hv [x]
          have hTransport := congrArg multiplier hMatch
          close_checked_trans hScale then hTransport
      constructor
      · intro hi
        have hUncovered : ¬ (∃ x : (ΔH i).support, P.IsG2 ∨ ∀ β,
            (P.posRootForm ℤ).rootLength β ≤ (P.posRootForm ℤ).rootLength (s x)) := hi
        run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Proving the Cartan square for an uncovered component"
        let idCartan : aH i →ₗ[ℝ] aH i := LinearMap.id
        prop81_step "split-square"
          have hSquareParameters := geometricLeviFactor_spherical_and_cartan_square_coordinates
            (H i) (H' j) (T_H i) (B_alg_H i) (T_H' j) (B_alg_H' j)
            (θ_H i) (θ_H' j) (aH i) (aH' j) (YH i) (YH' j) (cH i) (cH' j)
            (m_H i) (m_H' j) (ℓH i) (ℓH' j) (hGeom i) (hGeom' j)
            P Q Δ (ΔH i) s hq (P.posRootForm ℤ) (Q.posRootForm ℤ)
            (ΔH i) (ΔH' j) (Equiv.refl _) u (rootSystem a') rootMatch v hv hq'
            D.toLinearMap idCartan kD lD hD hDr c c' (cH i)
            (d i).toLinearMap (d' j).toLinearMap hdu hdv
          have hSquareScale := hSquareParameters (by
            intro x
            note_checked_application hActualScale := hs [x]
            run_tac do
              let goal ← Lean.Elab.Tactic.getMainGoal
              Lean.instantiateMVarDeclMVars goal
              goal.withContext do
                let actual := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "hActualScale")).toExpr
                let actualType ← Lean.Meta.whnf (← Lean.Meta.inferType actual)
                let target ← Lean.Meta.whnf (← goal.getType)
                let some (type, left, first) := actualType.eq? | throwError "expected the known scaling equality"
                let some (_, _, second) := target.eq? | throwError "expected the required scaling equality"
                let first := first.consumeMData.headBeta
                let second := second.consumeMData.headBeta
                unless first.isAppOfArity (Lean.Name.mkSimple "ite") 5 &&
                    second.isAppOfArity (Lean.Name.mkSimple "ite") 5 do
                  throwError "expected two conditional multipliers"
                let a := first.getAppArgs
                let b := second.getAppArgs
                let .const _ levels := first.getAppFn | throwError "expected ite"
                let sameCondition ← Lean.Meta.mkEqRefl a[1]!
                let trueCase ← Lean.Meta.withLocalDeclD (Lean.Name.mkSimple "condition") b[1]! fun h => do
                  let proof ← Lean.Meta.mkEqRefl a[3]!
                  Lean.Meta.mkLambdaFVars #[h] proof
                let negative := Lean.mkApp (Lean.mkConst ``Not) b[1]!
                let falseCase ← Lean.Meta.withLocalDeclD (Lean.Name.mkSimple "condition") negative fun h => do
                  let proof ← Lean.Meta.mkEqRefl a[4]!
                  Lean.Meta.mkLambdaFVars #[h] proof
                let mut bridge := Lean.mkConst ``ite_congr levels
                let mut bridgeType ← Lean.Meta.inferType bridge
                repeat
                  let body ← Lean.Meta.whnf bridgeType
                  let .forallE binder _ rest info := body | break
                  let value ←
                    if info.isInstImplicit then pure b[2]!
                    else match binder.toString with
                    | "α" => pure type
                    | "b" => pure a[1]!
                    | "c" => pure b[1]!
                    | "x" => pure a[3]!
                    | "y" => pure a[4]!
                    | "u" => pure b[3]!
                    | "v" => pure b[4]!
                    | "s" => pure a[2]!
                    | "h₁" => pure sameCondition
                    | "h₂" => pure trueCase
                    | "h₃" => pure falseCase
                    | _ => throwError "unexpected conditional-congruence argument {binder}"
                  bridge := Lean.mkApp bridge value
                  bridgeType := rest.instantiate1 value
                let .const _ eqLevels := actualType.getAppFn | throwError "expected Eq"
                let proof := Lean.mkAppN (Lean.mkConst ``Eq.trans eqLevels)
                  #[type, left, first, second, actual, bridge]
                let result ← prop81KernelType proof
                match Lean.Kernel.isDefEq (← Lean.getEnv) (← Lean.getLCtx) result target with
                | .ok true => goal.assign proof; Lean.Elab.Tactic.replaceMainGoal []
                | .ok false => throwError "the scaling equality has a different conclusion"
                | .error e => throwError "kernel equality check failed: {e.toMessageData (← Lean.getOptions)}")
          have splitConditions
              {I₀ J₀ V₀ W₀ V₁ W₁ : Type}
              [Finite I₀] [Finite J₀]
              [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup W₀] [Module ℝ W₀]
              [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
              (P₀ : RootPairing I₀ ℝ V₀ W₀) (Q₀ : RootPairing J₀ ℝ V₁ W₁)
              [P₀.IsCrystallographic] [Q₀.IsCrystallographic]
              (base₀ : P₀.Base) (base₁ : Q₀.Base) (vertices : base₁.support ↪ base₀.support)
              (form₀ : P₀.RootPositiveForm ℤ) (form₁ : Q₀.RootPositiveForm ℤ)
              (uncovered : ¬ ∃ z : base₁.support, P₀.IsG2 ∨
                ∀ k, form₀.rootLength k ≤ form₀.rootLength (vertices z)) :
              let multiplier (z : base₁.support) : ℝ :=
                if (∃ t : base₁.support, P₀.IsG2 ∨
                    ∀ k, form₀.rootLength k ≤ form₀.rootLength (vertices t)) ∧
                  (Q₀.IsG2 ∨ ∀ k, form₁.rootLength k ≤ form₁.rootLength z) then 2 else 1
              (∀ x y : base₁.support,
                multiplier x * Q₀.pairing x y = multiplier y * Q₀.pairing x y) ∧
              (∀ x : base₁.support,
                (LinearMap.id : W₁ →ₗ[ℝ] W₁) (Q₀.coroot x) = multiplier x • Q₀.coroot x) := by
            intro multiplier
            have hm (z : base₁.support) : multiplier z = 1 := by
              exact if_neg (fun h => uncovered h.1)
            constructor
            · intro x y
              rw [hm x, hm y]
            · intro x
              rw [hm x, one_smul, LinearMap.id_apply]
          have hSplitConditions := splitConditions P Q Δ (ΔH i) s
            (P.posRootForm ℤ) (Q.posRootForm ℤ) hUncovered
          note_checked_application hSplitComparison := hSquareScale
            [(hSplitConditions.1), (hSplitConditions.2)]
        prop81_step "split-unpack"
          obtain ⟨F₀, hSquare, hSpherical⟩ := hSplitComparison
        prop81_step "split-conclusion"
          have hId : (cH i).toLinearMap.comp (idCartan.comp (cH i).symm.toLinearMap) = LinearMap.id := by
            apply LinearMap.ext
            intro x
            change (cH i) ((cH i).symm x) = x
            exact (cH i).apply_symm_apply x
          refine ⟨F₀.toLinearMap, ?_, ?_⟩
          · have hComposition := congrArg
              (fun f : A_H i →ₗ[ℝ] A_H i => (d i).toLinearMap.comp (f.comp F₀.toLinearMap)) hId
            close_checked_trans hSquare then hComposition
          · close_checked_with hSpherical
      · intro hi
        run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Proving the Cartan square for a covered component"
        have hCovered : ∃ x : (ΔH i).support, P.IsG2 ∨ ∀ β,
            (P.posRootForm ℤ).rootLength β ≤ (P.posRootForm ℤ).rootLength (s x) := hi
        prop81_step "connected-square"
          have hSquareParameters := geometricLeviFactor_spherical_and_cartan_square_coordinates
            (H_ref i) (H' j) (T_ref i) (B_ref i) (T_H' j) (B_alg_H' j)
            (θ_ref i) (θ_H' j) (a_ref i) (aH' j) (Y_ref i) (YH' j) (c_ref i) (cH' j)
            (m_ref i) (m_H' j) (ℓ_ref i) (ℓH' j) (hGeom_ref i) (hGeom' j)
            P Q Δ (ΔH i) s hq (P.posRootForm ℤ) (Q.posRootForm ℤ)
            (Δ_ref i) (ΔH' j) (v_ref i) u (rootSystem a') rootMatch v hv hq'
            D.toLinearMap (D_ref_raw i) kD lD hD hDr c c' (cH i)
            (d i).toLinearMap (d' j).toLinearMap hdu hdv
          have hSquareScale := hSquareParameters (by
            intro x
            note_checked_application hActualScale := hs [x]
            run_tac do
              let goal ← Lean.Elab.Tactic.getMainGoal
              Lean.instantiateMVarDeclMVars goal
              goal.withContext do
                let actual := (← Lean.Meta.getLocalDeclFromUserName (Lean.Name.mkSimple "hActualScale")).toExpr
                let actualType ← Lean.Meta.whnf (← Lean.Meta.inferType actual)
                let target ← Lean.Meta.whnf (← goal.getType)
                let some (type, left, first) := actualType.eq? | throwError "expected the known scaling equality"
                let some (_, _, second) := target.eq? | throwError "expected the required scaling equality"
                let first := first.consumeMData.headBeta
                let second := second.consumeMData.headBeta
                unless first.isAppOfArity (Lean.Name.mkSimple "ite") 5 &&
                    second.isAppOfArity (Lean.Name.mkSimple "ite") 5 do
                  throwError "expected two conditional multipliers"
                let a := first.getAppArgs
                let b := second.getAppArgs
                let .const _ levels := first.getAppFn | throwError "expected ite"
                let sameCondition ← Lean.Meta.mkEqRefl a[1]!
                let trueCase ← Lean.Meta.withLocalDeclD (Lean.Name.mkSimple "condition") b[1]! fun h => do
                  let proof ← Lean.Meta.mkEqRefl a[3]!
                  Lean.Meta.mkLambdaFVars #[h] proof
                let negative := Lean.mkApp (Lean.mkConst ``Not) b[1]!
                let falseCase ← Lean.Meta.withLocalDeclD (Lean.Name.mkSimple "condition") negative fun h => do
                  let proof ← Lean.Meta.mkEqRefl a[4]!
                  Lean.Meta.mkLambdaFVars #[h] proof
                let mut bridge := Lean.mkConst ``ite_congr levels
                let mut bridgeType ← Lean.Meta.inferType bridge
                repeat
                  let body ← Lean.Meta.whnf bridgeType
                  let .forallE binder _ rest info := body | break
                  let value ←
                    if info.isInstImplicit then pure b[2]!
                    else match binder.toString with
                    | "α" => pure type
                    | "b" => pure a[1]!
                    | "c" => pure b[1]!
                    | "x" => pure a[3]!
                    | "y" => pure a[4]!
                    | "u" => pure b[3]!
                    | "v" => pure b[4]!
                    | "s" => pure a[2]!
                    | "h₁" => pure sameCondition
                    | "h₂" => pure trueCase
                    | "h₃" => pure falseCase
                    | _ => throwError "unexpected conditional-congruence argument {binder}"
                  bridge := Lean.mkApp bridge value
                  bridgeType := rest.instantiate1 value
                let .const _ eqLevels := actualType.getAppFn | throwError "expected Eq"
                let proof := Lean.mkAppN (Lean.mkConst ``Eq.trans eqLevels)
                  #[type, left, first, second, actual, bridge]
                let result ← prop81KernelType proof
                match Lean.Kernel.isDefEq (← Lean.getEnv) (← Lean.getLCtx) result target with
                | .ok true => goal.assign proof; Lean.Elab.Tactic.replaceMainGoal []
                | .ok false => throwError "the scaling equality has a different conclusion"
                | .error e => throwError "kernel equality check failed: {e.toMessageData (← Lean.getOptions)}")

          have coveredConditions
              {I₀ J₀ V₀ W₀ V₁ W₁ X₀ : Type}
              [Finite I₀] [Finite J₀]
              [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup W₀] [Module ℝ W₀]
              [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
              [AddCommGroup X₀] [Module ℝ X₀]
              (P₀ : RootPairing I₀ ℝ V₀ W₀) (Q₀ : RootPairing J₀ ℝ V₁ W₁)
              [P₀.IsCrystallographic] [Q₀.IsCrystallographic]
              (base₀ : P₀.Base) (base₁ : Q₀.Base) (vertices : base₁.support ↪ base₀.support)
              (form₀ : P₀.RootPositiveForm ℤ) (form₁ : Q₀.RootPositiveForm ℤ)
              (referencePairing : base₁.support → base₁.support → ℝ)
              (referenceCoroot : base₁.support → X₀) (referenceMap : X₀ →ₗ[ℝ] W₁)
              (q : base₁.support → ℝ)
              (hPairing : ∀ x y, q x * referencePairing x y = q y * Q₀.pairing x y)
              (hCoroot : ∀ x, referenceMap (referenceCoroot x) = q x • Q₀.coroot x)
              (covered : ∃ z : base₁.support, P₀.IsG2 ∨
                ∀ k, form₀.rootLength k ≤ form₀.rootLength (vertices z))
              (hQ : ∀ x : base₁.support, q x =
                (if Q₀.IsG2 ∨ ∀ k, form₁.rootLength k ≤ form₁.rootLength x then (2 : ℝ) else 1)) :
              let multiplier (z : base₁.support) : ℝ :=
                if (∃ t : base₁.support, P₀.IsG2 ∨
                    ∀ k, form₀.rootLength k ≤ form₀.rootLength (vertices t)) ∧
                  (Q₀.IsG2 ∨ ∀ k, form₁.rootLength k ≤ form₁.rootLength z) then 2 else 1
              (∀ x y : base₁.support,
                multiplier x * referencePairing x y = multiplier y * Q₀.pairing x y) ∧
              (∀ x : base₁.support,
                referenceMap (referenceCoroot x) = multiplier x • Q₀.coroot x) := by
            intro multiplier
            have hm (z : base₁.support) : multiplier z = q z := by
              rw [hQ z]
              simp only [multiplier, and_iff_right covered]
            constructor
            · intro x y
              simpa only [hm] using hPairing x y
            · intro x
              simpa only [hm] using hCoroot x
          have hReferencePairing := reference.pairing (E_sub i)
          note_checked_application hReferenceCoroot := hRefCoroot [i]
          have hCoveredGeometry := coveredConditions P Q Δ (ΔH i) s
            (P.posRootForm ℤ) (Q.posRootForm ℤ)
            (fun x y => (rootSystem (a_ref i)).pairing (v_ref i x) (v_ref i y))
            (fun x => (rootSystem (a_ref i)).coroot (v_ref i x))
            (D_ref_raw i) (q_ref i)
          note_checked_application hCoveredInputs := hCoveredGeometry
            [hReferencePairing, hReferenceCoroot, hCovered]
          have hCoveredConditions := hCoveredInputs (by
            intro x
            close_checked_conditional)
          note_checked_application hConnectedComparison := hSquareScale
            [(hCoveredConditions.1), (hCoveredConditions.2)]
        prop81_step "connected-unpack"
          obtain ⟨F₀, hSquare, hSpherical⟩ := hConnectedComparison
        prop81_step "connected-conclusion"
          refine ⟨F₀.toLinearMap, ?_, ?_⟩
          · close_checked_with hSquare
          · close_checked_with hSpherical

    · intro i hi proj localProj mE hmE hretE hprojE
      intro W normW complexW realW towerW finiteW δ₁ κ₁ hκ₁ hδirr hδendpoint hκgen hκirr hκres hκlevel ν₁ hν₁
      run_tac do IO.FS.writeFile "tmp/prop81/proposition81-remaining/retained-kernel-explicit-progress.txt" "Applying the real-parameter hypothesis"
      prop81_step "real-hypothesis"
        have hComparison := hrealFactor i (hCoveredRoot i hi)
      prop81_step "real-factors"
        set_option backward.isDefEq.respectTransparency true in
        have hResult := @hComparison mE hmE hretE hprojE W normW complexW realW towerW finiteW
          δ₁ κ₁ hκ₁ hδirr hδendpoint hκgen hκirr hκres hκlevel ν₁ hν₁
      prop81_step "real-conclusion"
        set_option backward.isDefEq.respectTransparency true in
        with_reducible exact hResult

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.originalAlgebraicLevis_dominant_ambientUnitary_iff
