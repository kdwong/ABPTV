import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitBorelCoverRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum

/-! # Equation (8.2)(b) on the original algebraic Levi -/

section
open Lean Meta Elab Tactic

private def abstractLocalValues (selected : Array FVarId) :
    List FVarId → Expr → MetaM (Expr × List Bool)
  | [], target => pure (target, [])
  | fvarId :: fvarIds, .letE name type value body nondep => do
    let (body, applied) ← abstractLocalValues selected fvarIds body
    if selected.contains fvarId then
      pure (.forallE name type body .default, true :: applied)
    else
      pure (.letE name type value body nondep, false :: applied)
  | fvarId :: fvarIds, .forallE name type body info => do
    if selected.contains fvarId then
      throwError "The selected variable is not a local definition."
    let (body, applied) ← abstractLocalValues selected fvarIds body
    pure (.forallE name type body info, true :: applied)
  | _, _ => throwError "The reverted context does not match the target binders."

elab "clear_values_together " names:ident,+ : tactic => withMainContext do
  let selected ← names.getElems.mapM getFVarId
  let first := (← sortFVarIds selected)[0]!
  let goal ← getMainGoal
  let (_, goal) ← goal.withRevertedFrom first fun original reverted => original.withContext do
    unless selected.all reverted.contains do
      throwError "The reverted context omitted a selected local definition."
    let (target, applied) ← abstractLocalValues selected reverted.toList (← instantiateMVars (← original.getType))
    unless ← isTypeCorrect target do
      throwError "The local values cannot be abstracted together in this context."
    let newProof ← mkFreshExprSyntheticOpaqueMVar target (← original.getTag)
    let (locals, conclusion) ← original.introNP reverted.size
    let arguments := (locals.toList.zip applied).filterMap fun (variableId, keep) =>
      if keep then some (mkFVar variableId) else none
    conclusion.assign (mkAppN newProof arguments.toArray)
    pure ((), reverted.map some, newProof.mvarId!)
  replaceMainGoal [goal]

end

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "VectorChart" E:arg => 𝓘(ℝ, E)
local notation "TangentOf" E:arg G:arg => GroupLieAlgebra (VectorChart E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] RealGroupPoints.over RealGroupPoints.groupObject RealGroupPoints.topology
  RealGroupPoints.smooth originalComponentIsogenyConnected originalComponentIsogenyAlgebraicGroup
  RealGroupPoints.charts RealGroupPoints.lieGroup RealGroupPoints.hausdorff
  originalComponentIsogenyRegularity RealGroupPoints.topologicalGroup tangentFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing

local instance algebraicLeviEquation82b_isAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local instance originalLeviFullFactor_fdRepReal {M : Type*} [Group M] (V : FDRep ℂ M) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance originalLeviFullFactor_fdRepTower {M : Type*} [Group M] (V : FDRep ℂ M) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

local instance originalLeviFullFactor_fdRepNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toAddMonoidHom (Module.finBasis ℂ V).equivFun.injective

local instance originalLeviFullFactor_fdRepComplexNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ) (Module.finBasis ℂ V).equivFun.toLinearMap

local instance originalLeviFullFactor_fdRepRealNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℂ V) → ℂ)
    ((Module.finBasis ℂ V).equivFun.toLinearMap.restrictScalars ℝ)

private theorem originalLevi_contMDiff_of_oneParameter
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (r : ℝ → H) (hc : Continuous r) (hzero : r 0 = 1)
    (hmul : ∀ s t, r (s + t) = r s * r t) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : ChartedSpace ℝ (Multiplicative ℝ) := realVectorGroupChartedSpace ℝ
  let : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) := realVectorGroupLieGroup ℝ
  let u : Multiplicative ℝ →* H :=
    { toFun := fun t ↦ r t.toAdd
      map_one' := hzero
      map_mul' := fun t v ↦ hmul t.toAdd v.toAdd }
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u : Multiplicative ℝ → H) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom u hc
  exact hs

set_option allowUnsafeReducibility true in
attribute [local irreducible] OriginalLeviEquation82b

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap false in
set_option maxHeartbeats 80000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Equation (8.2)(b) on the original Levi of a dominant imaginary
parameter, with the original normalized families on the ambient group
and on the prescribed algebraically simply connected simple groups.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalAlgebraicLevi_covering_unitarity
    {E_B E_K E_T V U X EndA : Type}
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [CompleteSpace E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup E_K] [NormedSpace ℝ E_K] [FiniteDimensional ℝ E_K]
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T] [CompleteSpace E_T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [ConnectedSpace X]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)] [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X) (hC : IsTopologicalDoubleCover C)
    (B_alg T : Subobject G)
    (hB_alg : IsClosedSubgroupScheme G B_alg)
    [IsAffine (B_alg : Grp (Over S)).X.left] [Smooth (B_alg : Grp (Over S)).X.hom]
    [GeometricallyConnected (B_alg : Grp (Over S)).X.hom]
    (hT : IsGeometricMaximalTorus ℝ ℂ G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (j : (T : Grp (Over S)) ⟶ (B_alg : Grp (Over S))) (hj : j ≫ B_alg.arrow = T.arrow)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (RP G)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ) (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hθC : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G))
    (c : a ≃ₗ[ℝ] V) (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.val)).im)
    (Y : a) (hY : ∀ α : a.root, α.val Y ≠ 0) (hYsimple : ∀ α : Δ.support, 0 < α.val.val Y)
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent G)
    (p : a.root → SL →* RP G) (hp : ∀ α, ContMDiff IS (Chart G) ∞ (p α))
    (hdp : ∀ α (x : GroupLieAlgebra IS SL),
      homLieDifferential (I := IS) (J := Chart G) (p α) x = φ α (sl2TangentLieEquiv x))
    (ρ : RP G →* EndAˣ) (hρ : ContMDiff (Chart G) 𝓘(ℝ, EndA) ∞ ρ)
    (hρi : Function.Injective ρ) (hρd : Function.Injective (homLieHom ρ hρ))
    (pos : Multiplicative V →* RP G) (hposi : Function.Injective pos)
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart G) (c.symm v : Tangent G)) :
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
    A = subgroupSchemePoints G T pt →
    (homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
    ∀ [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
      [ChartedSpace E_K K] [CompactSpace K] [Finite ↥(B ⊓ K)]
      [ChartedSpace E_T A] [LieGroup 𝓘(ℝ, E_T) ∞ A]
      {E_KC : Type} [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
      [ChartedSpace E_KC (C.preimage K)] [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage K)]
      [CompactSpace (C.preimage K)]
      (hB : ContMDiff 𝓘(ℝ, E_B) (Chart G) ∞ B.subtype)
      (hK : ContMDiff 𝓘(ℝ, E_K) (Chart G) ∞ K.subtype),
    Function.Injective (homLieHom B.subtype hB) →
    (homLieHom B.subtype hB).toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) →
    ∀ (m : B →* ↥(B ⊓ K)) [ContractibleSpace m.ker],
    Continuous m → (∀ z, m (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ : B →* Multiplicative V),
    ContMDiff 𝓘(ℝ, E_B) 𝓘(ℝ, V) ∞ (fun x ↦ (ℓ x).toAdd) →
    (∀ z : ↥(B ⊓ K), ℓ (Subgroup.inclusion inf_le_left z) = 1) →
    (∀ (x : GroupLieAlgebra 𝓘(ℝ, E_B) B) (hx : homLieHom B.subtype hB x ∈ a),
      mfderiv 𝓘(ℝ, E_B) 𝓘(ℝ, V) (fun b ↦ (ℓ b).toAdd) 1 x = c ⟨homLieHom B.subtype hB x, hx⟩) →
    ∀ (b : RP G → B) (k : RP G → K),
    ContMDiff (Chart G) 𝓘(ℝ, E_B) ∞ b → ContMDiff (Chart G) 𝓘(ℝ, E_K) ∞ k →
    (∀ x, (b x : RP G) * (k x : RP G) = x ∧ m (b x) = 1) →
    ∀ (ξ : a.root → ℝ → C.preimage K)
      (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, E_KC)) (IA := 𝓘(ℝ, E_T))
        C B K (compactCartanIntersection θ B) θ hθ hθi a φ ξ)
      (κ : Representation ℂ (C.preimage K) U)
      (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
        IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ),
    (preimageCover C K).IsGenuine κ →
    IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype) →
    (letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ (compactRootVectors hR) (1 / 2)) →
    (∀ α, ¬ Module.End.HasEigenvalue (κ (ξ α Real.pi)) (-1)) →
    ∀ (eT : Tangent (T : Grp (Over S)) ≃ₗ[ℝ] a),
    (∀ v, (eT v : Tangent G) = homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (realGroupHom T.arrow) v) →
    ∀ (χ : a.root → CharacterGroup R (T : Grp (Over S))),
    (letI : T.arrow.hom.hom.left.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
     ∀ α, IsAlgebraicAdjointWeight G.X.left (T : Grp (Over S)).X.left T.arrow.hom.hom.left (χ α) (φ α sl2E)) →
    (∀ α v, characterTangentFunctional (T : Grp (Over S)) (χ α) v = α.val (eT v)) →
    ∀ (cT : a.root → CocharacterGroup R (T : Grp (Over S))),
    (∀ α, eT (mfderiv 𝓘(ℝ, ℝ) (Chart (T : Grp (Over S))) (cocharacterRealMap (cT α))
      (1 : ℝˣ) (1 : ℝ)) = coroot α.val) →
    ∀ (H : J → Grp (Over S))
      [∀ i, IsAffine (H i).X.left] [∀ i, Smooth (H i).X.hom] [∀ i, GeometricallyConnected (H i).X.hom]
      [∀ i, ConnectedSpace (RP (H i))] [∀ i, IsKilling ℝ (Tangent (H i))] [∀ i, IsSimple ℝ (Tangent (H i))]
      (T_H : ∀ i, Subobject (H i)) (hT_H : ∀ i, IsClosedSubgroupScheme (H i) (T_H i))
      (hSplit_H : ∀ i, IsSplitTorus ℝ (T_H i : Grp (Over S)))
      (θ_H : ∀ i, MulAut (RP (H i))) (B_alg_H : ∀ i, Subobject (H i)),
    let B_H i := subgroupSchemePoints (H i) (B_alg_H i) pt
    (∀ i, borelThetaIntersection (θ_H i) (B_H i) = subgroupSchemePoints (H i) (T_H i) pt) →
    ∀ (aH : ∀ i, LieSubalgebra ℝ (Tangent (H i))) [∀ i, (aH i).IsCartanSubalgebra]
      [∀ i, IsTriangularizable ℝ (aH i) (Tangent (H i))]
      (ΔH : ∀ i, (rootSystem (aH i)).Base) (eH : ∀ i, E i ≃ (ΔH i).support)
      (YH : ∀ i, aH i),
    (∀ i (α : (ΔH i).support), 0 < α.val.val (YH i)) →
    (∀ i, IsAlgebraicallySimplyConnected ℝ (H i).X.left) →
    (∀ i (α β : E i), (rootSystem (aH i)).pairing (eH i α) (eH i β) =
      (rootSystem a).pairing α.val.val β.val.val) →
    (∀ i,
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      let : IsAffine (T_H i : Grp (Over S)).X.left := isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
      let : Smooth (T_H i : Grp (Over S)).X.hom := (hSplit_H i).smooth
      (homLieDifferential (I := Chart (T_H i : Grp (Over S))) (J := Chart (H i))
        (realGroupHom (T_H i).arrow)).toLinearMap.range = (aH i).toSubmodule) →
    let K_H i := cartanFixedSubgroup (θ_H i)
    let : ∀ i, IsAffine (T_H i : Grp (Over S)).X.left := fun i ↦
      let : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
      isAffine_of_isAffineHom (T_H i).arrow.hom.hom.left
    let : ∀ i, Smooth (T_H i : Grp (Over S)).X.hom := fun i ↦ (hSplit_H i).smooth
    ∀ (factorBorel : ∀ i, OriginalSimpleFactorBorelRealization
      (H i) (T_H i) (B_alg_H i) (θ_H i) (aH i) (YH i)),
    let A_H i := Model (T_H i : Grp (Over S))
    let F_B i := Fin (factorBorel i).borelDimension → ℝ
    let F_K i := Fin (factorBorel i).compactDimension → ℝ
    let : ∀ i, ChartedSpace (F_B i) (B_H i) := fun i ↦ (factorBorel i).borelChart
    let : ∀ i, ChartedSpace (F_K i) (K_H i) := fun i ↦ (factorBorel i).compactChart
    let : ∀ i, LieGroup 𝓘(ℝ, F_B i) ∞ (B_H i) := fun i ↦ (factorBorel i).borelGroup
    let : ∀ i, LieGroup 𝓘(ℝ, F_K i) ∞ (K_H i) := fun i ↦ (factorBorel i).compactGroup
    let norm i := (factorBorel i).normalization
    let cH i := (norm i).coordinates
    let m_H (i : J) : B_H i →* ↥(B_H i ⊓ K_H i) := (norm i).retraction
    let ℓH (i : J) : B_H i →* Multiplicative (A_H i) := (norm i).logarithm
    let rH (i : J) := (Finset.univ.filter (fun α : (aH i).root ↦ 0 < α.val (YH i))).image
      (fun α ↦ (α.val : aH i →ₗ[ℝ] ℝ).comp (cH i).symm.toLinearMap)
    ∀ {X_H : J → Type}
      [∀ i, Group (X_H i)] [∀ i, TopologicalSpace (X_H i)] [∀ i, IsTopologicalGroup (X_H i)]
      [∀ i, T2Space (X_H i)] [∀ i, ConnectedSpace (X_H i)]
      (C_H : ∀ i, AlgebraicDoubleCover (RP (H i)) (X_H i))
      (hC_H : ∀ i, IsTopologicalDoubleCover (C_H i))
      (factorCover : ∀ i, OriginalSplitBorelCoverRealization
        (H i) (T_H i) (B_alg_H i) (θ_H i) (aH i) (C_H i))
      (ϑ_H : ∀ i, H i ⟶ H i),
    (∀ i, ϑ_H i ≫ ϑ_H i = 𝟙 (H i)) →
    (∀ i (x : RP (H i)), θ_H i x = x ≫ (ϑ_H i).hom.hom) →
    (∀ i, @IsCompact (points ℝ (H i).X.left ℂ) (complexPointsTopology (H i).X.left)
      {z | z ≫ (ϑ_H i).hom.hom = points.map ℝ (H i).X.left Complex.conjAe.toAlgHom z}) →
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let r₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    ∃ (n : ℕ) (cL : ChartedSpace (Fin n → ℝ) L), letI := cL
    ∃ lL : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L, letI := lL
    ∃ (m_L : BL →* ↥(BL ⊓ KL)) (u : ∀ i, RP (H i) →* L)
      (hu : ∀ i, Continuous (L.subtype.comp (u i))),
      let f i := L.subtype.comp (u i)
      ∃ (eB : B_H = fun i ↦ B.comap (f i)) (eK : K_H = fun i ↦ K.comap (f i)),
      let m' : ∀ i, B.comap (f i) →* ↥(B.comap (f i) ⊓ K.comap (f i)) :=
        cast (congrArg₂ (fun P Q : ∀ i, Subgroup (RP (H i)) ↦
          ∀ i, P i →* ↥(P i ⊓ Q i)) eB eK) m_H
      let ℓ' : ∀ i, B.comap (f i) →* Multiplicative (A_H i) :=
        cast (congrArg (fun P : ∀ i, Subgroup (RP (H i)) ↦
          ∀ i, P i →* Multiplicative (A_H i)) eB) ℓH
      ∃ d : ∀ i, A_H i →L[ℝ] V,
        (∀ i (x : (ΔH i).support), d i (cH i ((rootSystem (aH i)).coroot x)) =
          c (coroot ((eH i).symm x).val.val.val)) ∧
        (∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i)
          (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
            ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
              ((rootSystem a).posRootForm ℤ).rootLength ((eH i).symm α).val.val)) ∧
        OriginalLeviEquation82b C B L θ u (E_L := Fin n → ℝ) (F := fun i ↦ Model (H i))
          hC hu m_L m' ℓ ℓ' r₀ rH νV Z d κ (EK := fun i ↦ Fin (factorBorel i).compactDimension → ℝ)
          (fun i α t ↦ (C_H i).proj ((factorCover i).rotation α t)) := by
  classical
  intro B A K I s L_alg L BL KL R₀ rₛ J E iT aT sT hCartan ha
  intro _ _ _ _ _ _ _ E_KC _ _ _ _ _ _ hB hK hBi hBr m _ hm hret ℓ hℓ hℓM hBLog b k hb hk hBK
  let := iT
  let := aT
  let := sT
  obtain ⟨hSmoothL, hData⟩ := exists_originalLevi_inducing_data_at_exponential
    G B_alg T hB_alg hT.1 hSplit j hj ϑ hϑ θ hreal hθ a ν Δ hdom Y hYsimple ha
    hCartan (hneg I) (EB := E_B) (EK := E_K) (A := V) hB hK hBr m hm hret ℓ hℓM b k hb hk hBK
  obtain ⟨nL, cL, nB, cBL, nK, cKL, lL, lBL, lKL, hcompactL, hfiniteL,
    m_L, b_L, k_L, hm_L, hret_L, hqBLevi, _, hb_L, hk_L, hBK_L, hL, ⟨cI, lI, hIinc⟩, hsc_L, hlpc_L⟩ :=
    hData
  let := cL
  let := cBL
  let := cKL
  let := cI
  let := lL
  let := lBL
  let := lKL
  let := lI
  let := hcompactL
  let := hfiniteL
  let : DiscreteTopology ↥(B ⊓ K) := Finite.instDiscreteTopology
  let := hsc_L
  let := hlpc_L
  let : IsClosedImmersion L_alg.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G s
  let : IsAffine (L_alg : Grp (Over S)).X.left := isAffine_of_isAffineHom L_alg.arrow.hom.hom.left
  let : Smooth (L_alg : Grp (Over S)).X.hom := hSmoothL
  intro ξ hR κ hκ hgenκ hirrκ hκlevel hκend eT heT χ hχ hχd cT hcTd
  have hambient := (rankOneRotation_monodromy_of_algebraic_cartan G T hT.1 hSplit ϑ hϑ hreal hc hCartan
    eT heT hC hR hθC hneg χ hχ hχd cT hcTd p hp hdp C hC).2
  intro H _ _ _ _ _ _ T_H hT_H hSplit_H θ_H B_alg_H B_H hCartan_H
    aH _ _ ΔH eH YH hYH hH hpair hTor K_H affineTor smoothTor factorBorel A_H F_B F_K chartB chartK lieB lieK norm cH m_H ℓH rH
  let := affineTor
  let := smoothTor
  let (i : J) : IsClosedImmersion (T_H i).arrow.hom.hom.left := hT_H i
  letI compactK (i : J) : CompactSpace (K_H i) := (factorBorel i).compact
  letI scKer (i : J) : SimplyConnectedSpace (m_H i).ker := (norm i).kernelSimplyConnected
  letI lpKer (i : J) : LocallyPathConnectedSpace (m_H i).ker := (norm i).kernelLocallyPathConnected
  let hcen i := (norm i).centerFinite
  have hcentK (i : J) : Subgroup.center (RP (H i)) ≤ K_H i := (norm i).center_le_compact
  have hBH (i : J) : ContMDiff 𝓘(ℝ, F_B i) (Chart (H i)) ∞ (B_H i).subtype :=
    (norm i).borelSmooth
  have hBHi (i : J) : Function.Injective (homLieHom (B_H i).subtype (hBH i)) :=
    (norm i).borelDifferentialInjective
  have hBHr (i : J) : (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range =
      (aH i).toSubmodule ⊔ ⨆ α : {α : (aH i).root // 0 < α.val (YH i)},
        (rootSpace (aH i) α.val.val).toSubmodule := (norm i).borelTangentImage
  have hm_H (i : J) : Continuous (m_H i) := (norm i).retractionContinuous
  have hret_H (i : J) (z : ↥(B_H i ⊓ K_H i)) :
      m_H i (Subgroup.inclusion inf_le_left z) = z := (norm i).retractionFixesCartan z
  let bH (i : J) : RP (H i) → B_H i := (norm i).borelFactor
  let kH (i : J) : RP (H i) → K_H i := (norm i).compactFactor
  have hbH (i : J) : ContMDiff (Chart (H i)) 𝓘(ℝ, F_B i) ∞ (bH i) := (norm i).borelFactorSmooth
  have hkH (i : J) : ContMDiff (Chart (H i)) 𝓘(ℝ, F_K i) ∞ (kH i) := (norm i).compactFactorSmooth
  have hBK_H (i : J) (g : RP (H i)) :
      (bH i g : RP (H i)) * (kH i g : RP (H i)) = g ∧ m_H i (bH i g) = 1 := (norm i).product g
  let dlog (i : J) := mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b : B_H i ↦ (ℓH i b).toAdd) 1
  have hℓH (i : J) : ContMDiff 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) ∞
      (fun b : B_H i ↦ (ℓH i b).toAdd) := (norm i).logarithmSmooth
  have hBHLog (i : J) (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i))
      (hx : homLieHom (B_H i).subtype (hBH i) x ∈ aH i) :
      dlog i x = cH i ⟨homLieHom (B_H i).subtype (hBH i) x, hx⟩ :=
    (norm i).logarithmDifferential x hx
  have hsurj_H (i : J) : Function.Surjective (dlog i) := (norm i).logarithmDifferentialSurjective
  have htrace_H (i : J) (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)) :
      (∑ α ∈ rH i, α) (dlog i x) = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) :=
    (norm i).logarithmTrace x
  intro X_H _ _ _ _ _ C_H hC_H factorCover ϑ_H hϑ_H hreal_H hc_H Z νV r₀
  let F_T i := Fin (factorCover i).torusDimension → ℝ
  let F_KC i := Fin (factorCover i).compactDimension → ℝ
  letI coverTorusChart (i : J) : ChartedSpace (F_T i) (borelThetaIntersection (θ_H i) (B_H i)) :=
    (factorCover i).torusChart
  letI coverTorusLie (i : J) : LieGroup 𝓘(ℝ, F_T i) ∞ (borelThetaIntersection (θ_H i) (B_H i)) :=
    (factorCover i).torusGroup
  letI coverCompactChart (i : J) : ChartedSpace (F_KC i) ((C_H i).preimage (K_H i)) := (factorCover i).compactChart
  letI coverCompactLie (i : J) : LieGroup 𝓘(ℝ, F_KC i) ∞ ((C_H i).preimage (K_H i)) := (factorCover i).compactGroup
  letI coverCompact (i : J) : CompactSpace ((C_H i).preimage (K_H i)) := (factorCover i).compact
  letI coverConnected (i : J) : ConnectedSpace ((C_H i).preimage (K_H i)) := (factorCover i).connected
  let hθ_H i := (factorCover i).involutionSmooth
  let hθi_H i := (factorCover i).inverseInvolutionSmooth
  let hθC_H i := (factorCover i).cartanInvolution
  let hKProj_H i := (factorCover i).projectionSmooth
  let hneg_H i := (factorCover i).negatesCartan
  let φ_H i := (factorCover i).rootLieHom
  let ξ_H i := (factorCover i).rotation
  let hR_H i := (factorCover i).rootFamily
  let q i := (factorCover i).rootHom
  let hq i := (factorCover i).rootHomSmooth
  let hdq i := (factorCover i).rootHomDifferential
  let hRoot_H i := (factorCover i).algebraicRoots
  have hGenM_H (i : J) : Subgroup.closure (Set.range (prescribedRootElements (hR_H i))) = ⊤ := by
    obtain ⟨e, χ, c, he, hχ, hχd, hcd⟩ := hRoot_H i
    exact prescribedRootElements_generate_of_algebraic_cartan (H i) (T_H i) (hT_H i)
      (hSplit_H i) (hCartan_H i) e he (hR_H i) (hC_H i) (hKProj_H i) (hθC_H i) (hneg_H i)
      χ hχ hχd c hcd (q i) (hq i) (hdq i)
  have hsource (i : J) {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [T2Space W] [ConnectedSpace W] (D : AlgebraicDoubleCover (RP (H i)) W) (hD : IsCoveringMap (D.proj : W → RP (H i))) :
      let Q := rootSystem (aH i)
      let form := Q.posRootForm ℤ
      (∃ α, Q.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α) ∧ ∀ α,
        let loop := rankOneRotationLoop (q i α) (hq i α).continuous
        hD.liftPath loop 1 (loop.source.trans D.proj.map_one.symm) 1 = 1 ↔
          ¬ (Q.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α) := by
    obtain ⟨e, χ, c, he, hχ, hχd, hcd⟩ := hRoot_H i
    exact rankOneRotation_monodromy_of_algebraic_cartan (H i) (T_H i) (hT_H i) (hSplit_H i) (ϑ_H i) (hϑ_H i)
      (hreal_H i) (hc_H i) (hCartan_H i) e he (hC_H i) (hR_H i) (hθC_H i) (hneg_H i)
      χ hχ hχd c hcd (q i) (hq i) (hdq i) D hD
  haveI (i : J) : Finite ↥(B_H i ⊓ K_H i) := by
    rw [← compactCartanIntersection_eq (θ_H i) (B_H i)]
    exact (compactCartanIntersection_finite_and_sq_eq_one (H i) (T_H i) (hT_H i)
      (hSplit_H i) (θ_H i) (B_H i) (hCartan_H i)).1
  haveI (i : J) : DiscreteTopology ↥(B_H i ⊓ K_H i) := Finite.instDiscreteTopology
  have hφN (α : a.root) := (hR.2.2.2.2.2 α).1
  have hψN (i : J) (α : (ΔH i).support) := ((hR_H i).2.2.2.2.2 α).1
  let ψ (i : J) (α : (ΔH i).support) := φ_H i α
  have hψE (i : J) (α : (ΔH i).support) : ψ i α sl2E ∈ rootSpace (aH i) (α.val.val : aH i → ℝ) :=
    weightSpace_le_genWeightSpace _ _ (hψN i α).2.2.2.1
  have hψF (i : J) (α : (ΔH i).support) :
      ψ i α sl2F ∈ rootSpace (aH i) (-α.val.val : Weight ℝ (aH i) (Tangent (H i))) :=
    cartan_root_hom_F_mem_rootSpace (aH i) (mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i))
      (hneg_H i) α.val (ψ i α) (hψN i α).2.2.2.1 (hψN i α).2.2.2.2.2
  obtain ⟨hfin, hrad, hdi, hLrange, jL, u, _, hu, _, huFin, hui, huRange,
    e, he, hmaps, hFactors⟩ :=
    exists_originalLevi_componentMaps_with_cartan_data G T hT.1 hSplit B hB θ hθ hθi hθC hCartan
      a hneg ν L_alg rfl φ (fun α ↦ (hφN α).2.1) (fun α ↦ (hφN α).2.2.2.1)
      (fun α ↦ (hφN α).2.2.2.2.2) p hp hdp Δ hdom Y hYsimple hBr ha hL
      H T_H hT_H hSplit_H θ_H hθ_H hθi_H B_H hCartan_H aH ΔH eH YH hYH ψ (fun i α ↦ q i α)
      hH hcen hpair (fun i α ↦ (hψN i α).2.1) hψE hψF (fun i α ↦ (hψN i α).2.2.2.2.2)
      (fun i α ↦ hq i α) (fun i α ↦ hdq i α) hTor hBH hBHr m m_H hm hm_H hret
      (fun i y ↦ ⟨⟨bH i y, (hBK_H i y).2⟩, kH i y, (hBK_H i y).1⟩) hcentK
  let := hfin
  let : Fintype J := Fintype.ofFinite J
  let := hrad
  let (i : J) : Finite (u i).ker := huFin i
  let f i := L.subtype.comp (u i)
  let hSubgroups i := (hFactors i).1
  have eB : B_H = fun i ↦ B.comap (f i) := funext fun i ↦ (hSubgroups i).1.symm
  have eK : K_H = fun i ↦ K.comap (f i) := funext fun i ↦ (hSubgroups i).2.1.symm
  obtain ⟨hML, hAcomm, hM_L, hBS⟩ := originalLevi_ambient_compactCartan_and_components G T hT hSplit
    ϑ hϑ θ hreal hc hθ hθi B hCartan a ν hneg ha hL hdi hLrange
  let rootMap (i : J) (α : (ΔH i).support) := ((eH i).symm α).val.val
  have hrootIndex (i : J) (α : (ΔH i).support) : (e ⟨i, α⟩).val.val = rootMap i α :=
    he i α
  have hSL₂ (i : J) (α : (ΔH i).support) : (f i).comp (q i α) = p (rootMap i α) :=
    (hmaps i α).trans (congrArg p (hrootIndex i α))
  have hlift (i : J) (x : C.preimage (B ⊓ K)) : ∃ v : RP (H i) ≃ₜ* RP (H i), ∀ y,
      f i (v y) = C.proj (x : X) * f i y * (C.proj (x : X))⁻¹ :=
    (hFactors i).2.2 ⟨C.proj (x : X), x.property⟩
  obtain ⟨hA, _, hAr⟩ := hR.2.2.2.1
  let : ChartedSpace (Fin nB → ℝ) ↥(B.subgroupOf L) := cBL
  let : ChartedSpace (Fin nK → ℝ) ↥(K.subgroupOf L) := cKL
  let : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ ↥(B.subgroupOf L) := lBL
  let : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ ↥(K.subgroupOf L) := lKL
  let : CompactSpace ↥(K.subgroupOf L) := hcompactL
  let : Finite ↥(B.subgroupOf L ⊓ K.subgroupOf L) := hfiniteL
  let Greal := RP G
  let Hreal (i : J) := RP (H i)
  let AmbientModel := Model G
  let FactorModel (i : J) := Model (H i)
  let LeviModel := Fin nL → ℝ
  let LeviBorelModel := Fin nB → ℝ
  let LeviCompactModel := Fin nK → ℝ
  let : HasCentralRadical ℝ (TangentOf AmbientModel Greal) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hξN (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hcξ (α : a.root) : Continuous (ξ α) := (hξN α).1.continuous
  have hξ₀ (α : a.root) : ξ α 0 = 1 := (hξN α).2.1
  have hξneg (α : a.root) (t : ℝ) : ξ α (-t) = (ξ α t)⁻¹ := (hξN α).map_neg t
  have hξproj (α : a.root) (t : ℝ) : C.proj (ξ α t) = p α (sl2Rotation t) :=
    congrFun ((hξN α).project_eq_map_sl2Rotation (hφN α).1 (p α) (hp α) (hdp α)) t
  have hquarter (α β : a.root) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ β (Real.pi / 2) * ξ α t * (ξ β (Real.pi / 2))⁻¹ = ξ ((rootSystem a).reflectionPerm β α) (ε * t) := by
    obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR p hp hdp hC hneg ρ hρ hρi α β
    cases ε
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa only [Bool.false_eq_true, if_false, neg_one_mul] using he t⟩
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa only [if_true, one_mul] using he t⟩
  have hξconj (x : C.preimage (B ⊓ K)) (α : a.root) :
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α (-t))) := by
    let m : C.preimage K := ⟨(x : X), x.property.2⟩
    let y := C.proj (x : X)
    have hAy : y ∈ borelThetaIntersection θ B := by
      have hx : y ∈ compactCartanIntersection θ B := (compactCartanIntersection_eq θ B).symm ▸ x.property
      exact hx.1
    have h := original_compact_rootRotation_signed_projected_conjugation (VectorChart AmbientModel) (VectorChart E_T)
      (VectorChart E_KC) a (C.proj.comp (C.preimage K).subtype) (borelThetaIntersection θ B).subtype
      hA hAr θ hθ hθi hneg α (φ α) (hφN α) (ξ α) (hξN α) m m.property
      (fun z ↦ hAcomm ⟨y, hAy⟩ z)
    simpa only [mul_assoc, inv_mul_eq_iff_eq_mul, MonoidHom.comp_apply,
      Subgroup.subtype_apply, m, Subgroup.coe_mk] using h
  let m := m_H
  let dL := homLieHom L.subtype hL
  have hf (i : J) : ContMDiff (VectorChart (FactorModel i)) (VectorChart AmbientModel) ∞ (f i) := hL.comp (hu i)
  let covered (i : J) :=
    ∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨ ∀ β,
      ((rootSystem a).posRootForm ℤ).rootLength β ≤
        ((rootSystem a).posRootForm ℤ).rootLength (rootMap i α)
  have hcases (i : J) : OriginalLeviFactorCoverCases C (C_H i) (f i) (covered i) := by
    let : LocallyPathConnectedSpace (Hreal i) := ChartedSpace.locallyPathConnectedSpace (FactorModel i) (Hreal i)
    let : PathConnectedSpace (Hreal i) := PathConnectedSpace.of_locallyPathConnectedSpace
    have hrot : covered i ↔ ∃ α : (ΔH i).support,
        let loop := rankOneRotationLoop (p (rootMap i α)) (hp (rootMap i α)).continuous
        hC.liftPath loop 1 (loop.source.trans C.proj.map_one.symm) 1 ≠ 1 :=
      exists_congr fun α ↦ (hambient (rootMap i α)).not_left.symm
    let B₁ := doubleCoverPullback C (f i)
    let hB₁ := isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i).continuous
    let rotation (α : (ΔH i).support) := rankOneRotationLoop (q i α) (hq i α).continuous
    have hreturn (α : (ΔH i).support) :=
      doubleCoverPullback_rankOneRotation_returns_iff C (f i) hC (hf i).continuous
        (q i α) (hq i α).continuous (p (rootMap i α)) (hp (rootMap i α)).continuous (hSL₂ i α)
    have hnclosed {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
        [T2Space W] [ConnectedSpace W] (D : AlgebraicDoubleCover (Hreal i) W)
        (hD : IsCoveringMap (D.proj : W → Hreal i)) :
        ∃ α : (ΔH i).support, hD.liftPath (rotation α) 1 ((rotation α).source.trans D.proj.map_one.symm) 1 ≠ 1 := by
      obtain ⟨⟨β, hβ⟩, hm⟩ := hsource i D hD
      obtain ⟨α, hα, hlen⟩ := ((rootSystem (aH i)).posRootForm ℤ).exists_mem_support_rootLength_eq (ΔH i) β
      exact ⟨⟨α, hα⟩, fun h ↦ (hm α).mp h (by rw [← hlen]; exact hβ)⟩
    refine ⟨fun hn ↦ ?_, fun hc ↦ ?_⟩
    · apply exists_doubleCoverPullback_section_of_not_pathConnected C (f i) hC (hf i).continuous
      intro hc
      letI := hc
      obtain ⟨α, hα⟩ := hnclosed B₁ hB₁
      exact hn (hrot.mpr ⟨α, fun h ↦ hα ((hreturn α).mpr h)⟩)
    · obtain ⟨α, hα⟩ := hrot.mp hc
      let Γ := hB₁.liftPath (rotation α) 1 ((rotation α).source.trans B₁.proj.map_one.symm)
      have hproj : B₁.proj (Γ 1) = 1 :=
        (congrFun (hB₁.liftPath_lifts (rotation α) 1 _) 1).trans (rotation α).target
      have hz : Γ 1 = B₁.z := ((B₁.kernel_iff _).mp hproj).resolve_left
        (fun h ↦ hα ((hreturn α).mp h))
      letI := DoubleCoverDifference.pathConnectedSpace_of_joined_kernel B₁ hB₁
        ⟨⟨Γ, hB₁.liftPath_zero (rotation α) 1 _, hz⟩⟩
      obtain ⟨e, he⟩ := DoubleCoverDifference.exists_equiv_of_agrees_on_detecting_loops
        B₁ (C_H i) hB₁ (hC_H i) rotation
        (fun β ↦ ((hsource i B₁ hB₁).2 β).trans ((hsource i (C_H i) (hC_H i)).2 β).symm)
        (fun hconn ↦ by
          letI := hconn
          exact hnclosed (DoubleCoverDifference.cover B₁ (C_H i))
            (DoubleCoverDifference.isCoveringMap_cover B₁ (C_H i) hB₁ (hC_H i)))
      refine ⟨e, he, ?_⟩
      exact (((C_H i).kernel_iff _).mp ((he B₁.z).trans B₁.proj_z)).resolve_left
        (fun h ↦ B₁.z_ne_one (e.injective (h.trans e.map_one.symm)))
  have hRot (i : J) :
      let K₁ := cartanFixedSubgroup (θ_H i)
      let connectedCover := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C (f i))
      let π := (doubleCoverPullback C (f i)).proj.comp connectedCover.subtype
      ∃ (rotation : (aH i).root → ℝ → K₁.comap π) (m : (aH i).root → ↥((B_H i).comap π ⊓ K₁.comap π)),
        (∀ α, Continuous (rotation α)) ∧ (∀ α, rotation α 0 = 1) ∧
        (∀ α s t, rotation α (s + t) = rotation α s * rotation α t) ∧ (∀ α, rotation α (4 * Real.pi) = 1) ∧
        Subgroup.closure (Set.range fun z : (aH i).root × ℝ ↦ rotation z.1 z.2) = ⊤ ∧
        (∀ α t, π (rotation α t) = q i α (sl2Rotation t)) ∧
        (∀ α, Subgroup.inclusion inf_le_right (m α) = rotation α Real.pi) ∧
        (∀ α β, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          rotation β (Real.pi / 2) * rotation α t * (rotation β (Real.pi / 2))⁻¹ =
            rotation ((rootSystem (aH i)).reflectionPerm β α) (ε * t)) ∧
        Subgroup.closure (Set.range fun α ↦ q i α (-1)) = B_H i ⊓ K₁ := by
    as_aux_lemma =>
      intro K₁ connectedCover π
      let D := C_H i
      let rot := ξ_H i
      let hR := hR_H i
      let : CompleteSpace (F_KC i) := FiniteDimensional.complete ℝ _
      let : HasCentralRadical ℝ (Tangent (H i)) :=
        hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
      have hξ (α : (aH i).root) := (hR.2.2.2.2.2 α).2.1
      have hgenK : Subgroup.closure (Set.range fun z : (aH i).root × ℝ ↦ rot z.1 z.2) = ⊤ := by
        rw [closure_compactRootRotations_eq_connectedComponentOfOne hR (hC_H i) (hKProj_H i) (hneg_H i)]
        apply SetLike.coe_injective
        exact PreconnectedSpace.connectedComponent_eq_univ _
      have hlift : ∃ v : X_H i →* connectedCover, Continuous v ∧ Function.Surjective v ∧ (∀ x, π (v x) = D.proj x) := by
        by_cases h : covered i
        · obtain ⟨e, he, hz⟩ := (hcases i).2 h
          obtain ⟨eR, hproj, _⟩ := exists_connectedLeviFactor_equiv_over_projection C (f i) D e he hz
          exact ⟨eR.symm.toMonoidHom, eR.symm.continuous, eR.symm.surjective, fun x ↦
            (hproj (eR.symm x)).symm.trans (congrArg D.proj (eR.apply_symm_apply x))⟩
        · obtain ⟨s, hs, hsec⟩ := (hcases i).1 h
          have hP := isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i).continuous
          obtain ⟨u, _, hu⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
            (doubleCoverPullback C (f i)).proj hP.isLocalHomeomorph s hs hsec
          exact ⟨u.toMonoidHom.comp D.proj, u.continuous.comp (hC_H i).continuous,
            u.surjective.comp D.surjective, fun x ↦ DFunLike.congr_fun hu (D.proj x)⟩
      obtain ⟨v, hv, hvs, hpv⟩ := hlift
      let vS (subgroup : Subgroup (Hreal i)) : D.preimage subgroup →* subgroup.comap π :=
        (v.comp (D.preimage subgroup).subtype).codRestrict _ fun x ↦ by
          change π (v x) ∈ subgroup
          exact (hpv x).symm ▸ x.property
      have hvS (subgroup : Subgroup (Hreal i)) : Continuous (vS subgroup) :=
        (hv.comp continuous_subtype_val).subtype_mk _
      have hvK : Function.Surjective (vS K₁) := by
        intro x
        obtain ⟨y, hy⟩ := hvs (x : connectedCover)
        exact ⟨⟨y, show D.proj y ∈ K₁ by rw [← hpv, hy]; exact x.property⟩, Subtype.ext hy⟩
      let rotation (α : (aH i).root) (t : ℝ) := vS K₁ (rot α t)
      let eM := MulEquiv.subgroupCongr (congrArg D.preimage (compactCartanIntersection_eq (θ_H i) (B_H i)))
      let m (α : (aH i).root) := vS (B_H i ⊓ K₁) (eM (prescribedRootElements hR α))
      have hproj (α : (aH i).root) (t : ℝ) : D.proj (rot α t) = q i α (sl2Rotation t) :=
        congrFun ((hξ α).project_eq_map_sl2Rotation (hKProj_H i) (q i α) (hq i α) (hdq i α)) t
      refine ⟨rotation, m, fun α ↦ (hvS K₁).comp (hξ α).1.continuous, ?_, ?_, ?_, ?_,
        fun α t ↦ (hpv (rot α t)).trans (hproj α t), fun _ ↦ Subtype.ext rfl, ?_, ?_⟩
      · intro α
        exact (congrArg (vS K₁) (hξ α).2.1).trans (map_one _)
      · intro α s t
        exact (congrArg (vS K₁) ((hξ α).2.2.1 s t)).trans (map_mul _ _ _)
      · intro α
        exact (congrArg (vS K₁) ((hξ α).four_pi_of_integrates D (hC_H i) K₁
          (hKProj_H i) (q i α) (hq i α) (hdq i α))).trans (map_one _)
      · have h := congrArg (Subgroup.map (vS K₁)) hgenK
        rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ hvK] at h
        exact h
      · intro α β
        let EndH := Matrix (Fin (factorBorel i).matrixDimension) (Fin (factorBorel i).matrixDimension) ℝ
        let : CompleteSpace EndH := cartanMatrixCompleteSpace
        let : ChartedSpace EndH EndHˣ := cartanMatrixUnitsChartedSpace
        obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse (A := EndH) hR (q i) (hq i) (hdq i)
          (hC_H i) (hneg_H i) (factorBorel i).faithfulRepresentation
          (factorBorel i).faithfulRepresentationSmooth (factorBorel i).faithfulRepresentationInjective α β
        cases ε
        · exact ⟨-1, Or.inr rfl, fun t ↦ by
            simpa only [rotation, map_mul, map_inv, Bool.false_eq_true, if_false, neg_one_mul]
              using congrArg (vS K₁) (he t)⟩
        · exact ⟨1, Or.inl rfl, fun t ↦ by
            simpa only [rotation, map_mul, map_inv, if_true, one_mul] using congrArg (vS K₁) (he t)⟩
      · let M := compactCartanIntersection (θ_H i) (B_H i)
        let pM := D.proj.subgroupComap M
        let aM := M.subtype.comp pM
        have he (α : (aH i).root) : aM (prescribedRootElements hR α) = q i α (-1) :=
          (hproj α Real.pi).trans (congrArg (q i α) sl2Rotation_pi)
        have himage : (⊤ : Subgroup (D.preimage M)).map aM = B_H i ⊓ K₁ := by
          rw [show aM = M.subtype.comp pM from rfl, ← Subgroup.map_map,
            Subgroup.map_top_of_surjective pM (D.proj.subgroupComap_surjective_of_surjective M D.surjective),
            ← MonoidHom.range_eq_map, Subgroup.range_subtype]
          exact compactCartanIntersection_eq (θ_H i) (B_H i)
        have h := congrArg (Subgroup.map aM) (hGenM_H i)
        rw [MonoidHom.map_closure, ← Set.range_comp, himage] at h
        simpa only [Function.comp_def, he] using h
  have hrot (i : J) (α : (aH i).root) :
      (fun t ↦ (C_H i).proj (ξ_H i α t)) = fun t ↦ q i α (sl2Rotation t) :=
    ((hR_H i).2.2.2.2.2 α).2.1.project_eq_map_sl2Rotation
      (hKProj_H i) (q i α) (hq i α) (hdq i α)
  have hrot' : (fun (i : J) (α : (aH i).root) t ↦ (C_H i).proj (ξ_H i α t)) =
      (fun (i : J) (α : (aH i).root) t ↦ q i α (sl2Rotation t)) :=
    funext fun i ↦ funext (hrot i)
  refine ⟨nL, cL, lL, m_L, u, fun i ↦ (hL.comp (hu i)).continuous, eB, eK, ?_⟩
  have hKsrc : K_H = fun i ↦ cartanFixedSubgroup (θ_H i) := rfl
  clear_values_together B_H, K_H, scKer, lpKer, bH, kH, m_H, ℓH, compactK, lieB, lieK, chartB, chartK,
    coverTorusChart, coverTorusLie, coverCompactChart, coverCompactLie, coverCompact, coverConnected
  subst eB
  subst eK
  intro m'₀ ℓ'₀
  have hM_H (i : J) := (hSubgroups i).2.2.1
  have hsq (i : J) := (hSubgroups i).2.2.2.2
  have hdf (i : J) : homLieHom (f i) (hf i) = dL.comp (homLieHom (u i) (hu i)) :=
    homLieHom_comp (u i) L.subtype (hu i) hL
  have hfi (i : J) : Function.Injective (homLieHom (f i) (hf i)) := by
    rw [hdf]
    exact hdi.comp (hui i)
  have hdData (i : J) := by
    let : SimplyConnectedSpace (m i).ker := scKer i
    let : Finite ((B.comap (f i)) ⧸ Subgroup.connectedComponentOfOne ((B.comap (f i)))) :=
      finite_components_of_finite_character_connected_kernel (m i)
    exact originalLeviFactor_logarithm_coordinates_of_cartan_map (E := Model G) (F := FactorModel i) (EB := E_B) (EH := F_B i) (f i) (hf i) (hfi i)
      B hB a (aH i) (ΔH i) (rootMap i) (hFactors i).2.1.1
      (fun α ↦ ((hFactors i).2.1.2 α).trans
        (congrArg (fun β : a.root ↦ (coroot β.val : Tangent G)) (hrootIndex i α)))
      (YH i) c (cH i) ℓ hℓ (B.comap (f i)) le_rfl (hBH i) (hBHi i) (ℓH i) (hℓH i)
      (hBHr i) hBLog (hBHLog i)
  let d (i : J) := (hdData i).choose
  have hD (i : J) := (hdData i).choose_spec
  let aL := a.comap dL
  obtain ⟨haL, eL, _⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν dL hdi hLrange
  let : aL.IsCartanSubalgebra := haL
  let : IsLieAbelian aL := (show Function.Injective eL.toLieHom from eL.injective).isLieAbelian inferInstance
  have haLab (x : TangentOf LeviModel L) (hx : x ∈ aL) (y : TangentOf LeviModel L) (hy : y ∈ aL) :
      ⁅x, y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero aL aL ⟨x, hx⟩ ⟨y, hy⟩)
  obtain ⟨uZ, huZ, huZi, huZd, huZRange, hZAbelian, hZCartan, hBZ, hKZ, hlogZ, _⟩ :=
    exists_originalLevi_splitCentralCoordinate (E := Model G) (E_L := LeviModel) (E_B := E_B) L B hL hB a c ν θ hθ hneg pos hposi hpos ℓ hℓ
      hdi hLrange hBi (hBr.symm ▸ le_sup_left) hBLog
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : ChartedSpace Z (Multiplicative Z) := realVectorGroupChartedSpace Z
  let : LieGroup (VectorChart Z) ∞ (Multiplicative Z) := realVectorGroupLieGroup Z
  let : IsTopologicalGroup (Multiplicative Z) := topologicalGroup_of_lieGroup (VectorChart Z) ∞
  let BZ := B.comap (L.subtype.comp uZ)
  let KZ := (K).comap (L.subtype.comp uZ)
  have hBZ_top : BZ = ⊤ := hBZ
  have hKZ_bot : KZ = ⊥ := hKZ
  let : Fact (IsOpen (BZ : Set (Multiplicative Z))) := ⟨by rw [hBZ_top]; exact isOpen_univ⟩
  let : DiscreteTopology KZ := by rw [hKZ_bot]; infer_instance
  let cBZ : ChartedSpace Z BZ := openSubgroupChartedSpace BZ
  let lBZ : LieGroup (VectorChart Z) ∞ BZ := openSubgroupLieGroup (VectorChart Z) BZ
  let cKZ : ChartedSpace (Fin 0 → ℝ) KZ := ChartedSpace.ofDiscreteTopology
  have hZData := splitCentralVectorGroup_inducingData (V := V) Z BZ KZ hBZ_top hKZ_bot
  obtain ⟨lKZ, hcompactZ, hfiniteZ, hmZ, hretZ, hbZ, hkZ, hBKZ, hℓZ, _, hsurjZ, htraceB_Z, hscZ, hlpZ⟩ := hZData
  let mZ : BZ →* ↥(BZ ⊓ KZ) := 1
  let bZ (x : Multiplicative Z) : BZ := ⟨x, hBZ_top.symm ▸ Subgroup.mem_top x⟩
  let kZ (_ : Multiplicative Z) : KZ := 1
  let H' (i : Option J) := i.elim (Multiplicative Z) Hreal
  let F' (i : Option J) := i.elim (β := Type) Z FactorModel
  let J' (i : Option J) := i.elim (β := Type) Z F_B
  let W' (i : Option J) := i.elim (Fin 0 → ℝ) F_K
  let A' (i : Option J) := i.elim (β := Type) Z A_H
  letI groupH' (i : Option J) : Group (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : TopologicalSpace (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : IsTopologicalGroup (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : T2Space (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : ConnectedSpace (H' i) := by
    cases i with
    | none => exact inferInstanceAs (ConnectedSpace Z)
    | some i => exact inferInstanceAs (ConnectedSpace (Hreal i))
  let (i : Option J) : NormedAddCommGroup (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : CompleteSpace (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : ChartedSpace (F' i) (H' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (F' i) (H' i))
      (realVectorGroupChartedSpace Z) (fun j ↦ inferInstanceAs (ChartedSpace (FactorModel j) (Hreal j))) i
  let (i : Option J) : LieGroup (VectorChart (F' i)) ∞ (H' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (F' i)) ∞ (H' i))
      (realVectorGroupLieGroup Z) (fun j ↦ inferInstanceAs (LieGroup (VectorChart (FactorModel j)) ∞ (Hreal j))) i
  let : SimplyConnectedSpace (Multiplicative Z) := inferInstanceAs (SimplyConnectedSpace Z)
  let : LocallyPathConnectedSpace (Multiplicative Z) := inferInstanceAs (LocallyPathConnectedSpace Z)
  let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
  let : IsMulTorsionFree (H' none) := inferInstanceAs (IsMulTorsionFree (Multiplicative Z))
  let g (i : Option J) : @MonoidHom (H' i) L (groupH' i).toMulOneClass.toMulOne _ := by
    cases i with | none => exact uZ | some j => exact u j
  have hg (i : Option J) : ContMDiff (VectorChart (F' i)) (VectorChart LeviModel) ∞ (g i) := by
    cases i with | none => exact huZ | some j => exact hu j
  let (i : Option J) : Finite (g i).ker := by
    cases i with
    | none =>
      change Finite uZ.ker
      rw [MonoidHom.ker_eq_bot _ huZi]
      infer_instance
    | some i => exact inferInstanceAs (Finite (u i).ker)
  have hgi (i : Option J) : Function.Injective (homLieHom (g i) (hg i)) := by
    cases i with | none => exact huZd | some j => exact hui j
  have hgRange (i : Option J) : (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (LieAlgebra.center ℝ (TangentOf LeviModel L)).toSubmodule
        (fun k ↦ (jL k).val.toSubmodule.map (derivedSeries ℝ (TangentOf LeviModel L) 1).incl.toLinearMap) := by
    cases i with | none => exact huZRange | some j => exact huRange j
  let T_Z := TangentOf Z (Multiplicative Z)
  let : IsLieAbelian T_Z := hZAbelian
  let a' (i : Option J) : LieSubalgebra ℝ (TangentOf (F' i) (H' i)) :=
    Option.rec (motive := fun i ↦ LieSubalgebra ℝ (TangentOf (F' i) (H' i)))
      (⊤ : LieSubalgebra ℝ T_Z) aH i
  let (i : Option J) : (a' i).IsCartanSubalgebra := by
    cases i with
    | none => exact inferInstanceAs ((⊤ : LieSubalgebra ℝ T_Z).IsCartanSubalgebra)
    | some i => exact inferInstanceAs ((aH i).IsCartanSubalgebra)
  have ha'_L (i : Option J) : a' i ≤ aL.comap (homLieHom (g i) (hg i)) := by
    cases i with
    | none => exact fun x _ ↦ hZCartan aL x
    | some i =>
      intro x hx
      change dL (homLieHom (u i) (hu i) x) ∈ a
      exact (DFunLike.congr_fun (hdf i) x) ▸ (hFactors i).2.1.1 hx
  let B' (i : Option J) := B.comap (L.subtype.comp (g i))
  let K' (i : Option J) := (K).comap (L.subtype.comp (g i))
  let (i : Option J) : ChartedSpace (J' i) (B' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (J' i) (B' i))
      cBZ (fun j ↦ inferInstanceAs (ChartedSpace (F_B j) ((B.comap (f j))))) i
  let (i : Option J) : ChartedSpace (W' i) (K' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (W' i) (K' i))
      cKZ (fun j ↦ inferInstanceAs (ChartedSpace (F_K j) ((K.comap (f j))))) i
  let (i : Option J) : LieGroup (VectorChart (J' i)) ∞ (B' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (J' i)) ∞ (B' i))
      lBZ (fun j ↦ inferInstanceAs (LieGroup (VectorChart (F_B j)) ∞ ((B.comap (f j))))) i
  let (i : Option J) : LieGroup (VectorChart (W' i)) ∞ (K' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (W' i)) ∞ (K' i))
      lKZ (fun j ↦ inferInstanceAs (LieGroup (VectorChart (F_K j)) ∞ ((K.comap (f j))))) i
  let (i : Option J) : CompactSpace (K' i) := by
    cases i with
    | none => exact hcompactZ
    | some i => exact inferInstanceAs (CompactSpace ((K.comap (f i))))
  let (i : Option J) : Finite ↥(B' i ⊓ K' i) := by
    cases i with
    | none => exact hfiniteZ
    | some i => exact inferInstanceAs (Finite ↥((B.comap (f i)) ⊓ (K.comap (f i))))
  let (i : Option J) : DiscreteTopology ↥(B' i ⊓ K' i) := Finite.instDiscreteTopology
  let m' : ∀ (i : Option J), B' i →* ↥(B' i ⊓ K' i) :=
    Option.rec mZ m
  let b' : ∀ (i : Option J), H' i → B' i :=
    Option.rec bZ bH
  let k' : ∀ (i : Option J), H' i → K' i :=
    Option.rec kZ kH
  let ℓ' : ∀ (i : Option J), B' i →* Multiplicative (A' i) :=
    Option.rec BZ.subtype ℓH
  let r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ) := fun i ↦ by
    cases i with
    | none => exact ∅
    | some i => exact rH i
  let d' : ∀ i, A' i →L[ℝ] V := fun i ↦ by
    cases i with
    | none => exact Z.subtypeL
    | some i => exact d i
  let I' (i : Option J) := i.elim PEmpty (fun j ↦ (aH j).root)
  let (i : J) : Finite (I' (some i)) := inferInstanceAs (Finite (aH i).root)
  let (i : J) : (rootSystem (aH i)).IsCrystallographic := inferInstance
  let (i : J) : (rootSystem (aH i)).IsReduced := inferInstance
  let (i : J) : (rootSystem (aH i)).IsRootSystem := inferInstance
  let : IsEmpty (I' none) := inferInstanceAs (IsEmpty PEmpty)
  let (i : Option J) : SimplyConnectedSpace (m' i).ker := by
    cases i with
    | none => exact hscZ
    | some i => exact inferInstanceAs (SimplyConnectedSpace (m i).ker)
  let (i : Option J) : LocallyPathConnectedSpace (m' i).ker := by
    cases i with
    | none => exact hlpZ
    | some i => exact inferInstanceAs (LocallyPathConnectedSpace (m i).ker)
  let (i : Option J) : ConnectedSpace (m' i).ker := by
    let : SimplyConnectedSpace (m' i).ker := inferInstance
    infer_instance
  have hm' : ∀ (i : Option J), Continuous (m' i) :=
    Option.rec hmZ hm_H
  have hret' : ∀ (i : Option J) (z : ↥(B' i ⊓ K' i)), m' i (Subgroup.inclusion inf_le_left z) = z :=
    Option.rec hretZ hret_H
  have hb' : ∀ (i : Option J), ContMDiff (VectorChart (F' i)) (VectorChart (J' i)) ∞ (b' i) :=
    Option.rec hbZ hbH
  have hk' : ∀ (i : Option J), ContMDiff (VectorChart (F' i)) (VectorChart (W' i)) ∞ (k' i) :=
    Option.rec hkZ hkH
  have hBK' : ∀ (i : Option J) (x : H' i), (b' i x : H' i) * (k' i x : H' i) = x ∧ m' i (b' i x) = 1 :=
    Option.rec hBKZ hBK_H
  have hℓ' : ∀ (i : Option J), ContMDiff (VectorChart (J' i)) (VectorChart (A' i)) ∞ (fun b : B' i ↦ (ℓ' i b).toAdd) :=
    Option.rec hℓZ hℓH
  have hlog' : ∀ (i : Option J) (b : B' i), d' i (ℓ' i b).toAdd = (ℓ ((L.subtype.comp (g i)).subgroupComap B b)).toAdd :=
    Option.rec (fun b ↦ (hlogZ b).symm) (fun i ↦ (hD i).2.2.2)
  have hsurj' : ∀ (i : Option J), Function.Surjective
      (mfderiv (VectorChart (J' i)) (VectorChart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1) :=
    Option.rec hsurjZ hsurj_H
  have htrace' (i : Option J) (x : TangentOf (J' i) (B' i)) : (∑ α ∈ r' i, α)
      (mfderiv (VectorChart (J' i)) (VectorChart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) := by
    cases i with
    | none =>
      rw [show r' none = ∅ from rfl, Finset.sum_empty, LinearMap.zero_apply]
      exact (htraceB_Z x).symm
    | some i => exact htrace_H i x
  let : ChartedSpace LeviBorelModel (B.comap L.subtype) := ‹ChartedSpace LeviBorelModel BL›
  let : LieGroup (VectorChart LeviBorelModel) ∞ (B.comap L.subtype) := ‹LieGroup (VectorChart LeviBorelModel) ∞ BL›
  obtain ⟨hsurj_L, htrace_L⟩ := originalLinearLeviBorel_logarithmic_surjective_and_trace
    B L (ED := LeviBorelModel) hB hL hIinc a Y hY ν c ℓ hℓ hBr hLrange hBLog
  let qB := L.subtype.subgroupComap B
  have hretn (i : J) (α : (ΔH i).support) :
      (νV (c ((rootSystem a).coroot (rootMap i α)))).im = 0 := by
    simpa only [νV, LinearMap.comp_apply, LinearEquiv.coe_coe, c.symm_apply_apply,
      rootSystem_coroot_apply, ← hrootIndex i α] using
      (e ⟨i, α⟩).property
  refine ⟨d, fun i ↦ (hD i).2.2.1, hcases, ?_⟩
  rw [hrot']
  unfold OriginalLeviEquation82b
  let G₀ := C.preimage L
  let projectionLevi := C.proj.subgroupComap L
  let hLeviCover := preimage_proj_isCoveringMap C L hC
  let B₀ := (preimageCover C L).preimage (B.subgroupOf L)
  let K₀ := (preimageCover C L).preimage (K.subgroupOf L)
  let S₀ := Subgroup.connectedComponentOfOne G₀
  let cG₀ : ChartedSpace LeviModel G₀ := localHomeomorphPullbackChartedSpace hLeviCover.isLocalHomeomorph
  let cB₀ : ChartedSpace LeviBorelModel B₀ := localHomeomorphPullbackChartedSpace
    (hLeviCover.restrictPreimage (B.subgroupOf L : Set L)).isLocalHomeomorph
  let cK₀ : ChartedSpace LeviCompactModel K₀ := localHomeomorphPullbackChartedSpace
    (hLeviCover.restrictPreimage (K.subgroupOf L : Set L)).isLocalHomeomorph
  let factorMap (i : Option J) := L.subtype.comp (g i)
  let factorCover (i : Option J) := doubleCoverPullback C (factorMap i)
  let factorFull (i : Option J) := doubleCoverPullbackSubgroup C (factorMap i)
  let factorConn (i : Option J) := Subgroup.connectedComponentOfOne (factorFull i)
  let factorProjection (i : Option J) := (factorCover i).proj.comp (factorConn i).subtype
  let borelConn (i : Option J) := (B' i).comap (factorProjection i)
  let compactConn (i : Option J) := (K' i).comap (factorProjection i)
  let cartanConn (i : Option J) := borelConn i ⊓ compactConn i
  let borelFull (i : Option J) := (factorCover i).preimage (B' i)
  let compactFull (i : Option J) := (factorCover i).preimage (K' i)
  let cartanFull (i : Option J) := borelFull i ⊓ compactFull i
  let matrixLevi := ρ.comp L.subtype
  have matrixLeviSmooth := hρ.comp hL
  have matrixLeviInjective := hρi.comp L.subtype_injective
  let factorRootHom := q
  let ambientRootHom := p
  let AmbientRoot := a.root
  let ambientRootSystem := rootSystem a
  let factorRootSystem (i : J) := rootSystem (aH i)
  let ambientLog := ℓ
  have hℓ_L := hℓ.comp hqBLevi
  let k₀A : K₀ →* C.preimage K := G₀.subtype.subgroupComap (C.preimage K)
  let i₀A : ↥(C.preimage (B ⊓ K)) →* C.preimage K :=
    Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
  let jF (i : J) : ↥(cartanFull (some i)) →* C.preimage (B ⊓ K) :=
    doubleCoverPullbackPreimageToAmbient C (factorMap (some i)) (B ⊓ K)
  let kRA (i : Option J) : compactConn i →* C.preimage K :=
    (doubleCoverPullbackPreimageToAmbient C (factorMap i) K).comp
      ((factorConn i).subtype.subgroupComap (compactFull i))
  let ρ := κ.comp i₀A
  let κ₀ := κ.comp k₀A
  let ρ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
  let ℓ₀ : B₀ →* Multiplicative V := ℓ.comp ((C.proj.comp G₀.subtype).subgroupComap B)
  let ℓConn (i : Option J) : borelConn i →* Multiplicative (A' i) :=
    (ℓ' i).comp ((factorProjection i).subgroupComap (B' i))
  let ℓF (i : J) : borelFull (some i) →* Multiplicative (A' (some i)) :=
    (ℓ' (some i)).comp ((factorCover (some i)).proj.subgroupComap (B' (some i)))
  let : ChartedSpace LeviModel G₀ := cG₀
  let : ChartedSpace LeviBorelModel B₀ := cB₀
  let : ChartedSpace LeviCompactModel K₀ := cK₀
  let : Finite projectionLevi.ker := proj_ker_finite (preimageCover C L)
  let : DiscreteTopology ↥(B.subgroupOf L ⊓ K.subgroupOf L) := Finite.instDiscreteTopology
  have hInducing := exists_leviFactor_inducing_data_of_covering
    (G := ↥L) (E := ↥G₀) (F := LeviModel) (J := LeviBorelModel) (T := LeviCompactModel)
    projectionLevi hLeviCover (preimage_proj_surjective C L)
    (B.subgroupOf L) (K.subgroupOf L) m_L hm_L hret_L b_L k_L hb_L hk_L hBK_L
  dsimp only at hInducing
  obtain ⟨lG₀, lB₀, lK₀, hcompact₀, hdiscrete₀, m₀, b₀, k₀, hm₀, hret₀, hproj₀,
    hsimply₀, hpath₀, hb₀, hk₀, hBK₀⟩ := hInducing
  let : LieGroup 𝓘(ℝ, LeviModel) ∞ G₀ := lG₀
  let : LieGroup 𝓘(ℝ, LeviBorelModel) ∞ B₀ := lB₀
  let : LieGroup 𝓘(ℝ, LeviCompactModel) ∞ K₀ := lK₀
  let : ChartedSpace LeviCompactModel ↥((C.preimage K).comap (C.preimage L).subtype) := cK₀
  let : LieGroup 𝓘(ℝ, LeviCompactModel) ∞ ↥((C.preimage K).comap (C.preimage L).subtype) := lK₀
  let : CompactSpace K₀ := hcompact₀
  let : Finite ↥(B₀ ⊓ K₀) := finite_comap_of_finite_ker projectionLevi (B.subgroupOf L ⊓ K.subgroupOf L)
  let := hsimply₀
  let := hpath₀
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := hdiscrete₀
  have hfin : ∀ (i : Option J) (hi : i ≠ none), Finite (Subgroup.center (H' i)) :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i hi ↦ hcen i)
  have hcent : ∀ (i : Option J) (hi : i ≠ none), Subgroup.center (H' i) ≤ (K' i) :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i hi ↦ hcentK i)
  have hMH (i : Option J) : (B' i) ⊓ (K' i) = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, F' i)) (a' i).toSubmodule : Set (H' i)) ⊓ (K' i) := by
    cases i with
    | none => rw [hKZ_bot, inf_bot_eq, inf_bot_eq]
    | some i => exact hM_H i
  obtain ⟨product⟩ :=
    exists_originalLeviCoveringProduct (E := LeviModel) (F := F') (H := H') C hC B K L matrixLevi matrixLeviSmooth matrixLeviInjective jL g hg huZi aL a' haLab ha'_L
      m_L hm_L hret_L m' b' k' hBK' hfin hcent hM_L hMH hgi hgRange
  let qB₀ := projectionLevi.subgroupComap (B.subgroupOf L)
  have hqB₀ : IsLocalDiffeomorph (VectorChart LeviBorelModel) (VectorChart LeviBorelModel) ∞ (qB₀ : B₀ → B.subgroupOf L) :=
    localHomeomorphPullback_isLocalDiffeomorph
      (hLeviCover.restrictPreimage (B.subgroupOf L : Set L)).isLocalHomeomorph
  let ℓLinear := ambientLog.comp qB
  have hlogComp : ℓ₀ = ℓLinear.comp qB₀ := MonoidHom.ext fun _ ↦ rfl
  have hℓ₀ : ContMDiff (VectorChart LeviBorelModel) (VectorChart V) ∞ (fun x : B₀ ↦ (ℓ₀ x).toAdd) := by
    rw [hlogComp]
    exact hℓ_L.comp hqB₀.contMDiff
  have htrace (Y : TangentOf LeviBorelModel B₀) :
      (∑ α ∈ r₀, α) (mfderiv (VectorChart LeviBorelModel) (VectorChart V) (fun y : B₀ ↦ (ℓ₀ y).toAdd) 1 Y) =
        LinearMap.trace ℝ (TangentOf LeviBorelModel B₀) (LieAlgebra.ad ℝ (TangentOf LeviBorelModel B₀) Y) := by
    rw [hlogComp]
    exact (vectorCharacter_logarithm_normalization_of_localDiffeomorph qB₀ hqB₀
      ℓLinear r₀ hℓ_L hsurj_L htrace_L).2 Y
  have hreal (i : J) (x : A' (some i)) : (νV (d' (some i) x)).im = 0 := by
    let b := (ΔH i).toCoweightBasis.map (cH i)
    have hz : Complex.imLm.comp (νV.comp (d' (some i)).toLinearMap) = 0 := by
      apply b.ext
      intro a
      change (νV (d' (some i) (b a))).im = 0
      rw [show b a = cH i ((factorRootSystem i).coroot a) from by
        simp only [b, Module.Basis.map_apply, RootPairing.Base.toCoweightBasis_apply], (hD i).2.2.1]
      exact hretn i a
    exact DFunLike.congr_fun hz x
  let Mκ := (C.preimage B).comap (C.preimage K).subtype
  let ρK : Representation ℂ Mκ U := κ.comp Mκ.subtype
  let : IsSimpleModule ℂ[Mκ] ρK.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρK).mp hirrκ
  let : Nontrivial ρK.asModule := IsSimpleModule.nontrivial ℂ[Mκ] ρK.asModule
  let : Nontrivial U := ρK.asModuleEquiv.symm.toEquiv.nontrivial
  have hexists : ∃ T : ∀ i, Subrepresentation (ρ.comp (jF i)), ∀ i, IsIrreducible (T i).toRepresentation := by
    have hT (i : J) := exists_irreducible_subrepresentation_of_finite (ρ.comp (jF i))
    choose T hσ using hT
    exact ⟨T, hσ⟩
  refine ⟨hreal, m₀, hm₀, hret₀, hproj₀, hexists, ?_⟩
  intro T hσ
  let σ (i : J) := (T i).toRepresentation
  have hσemb (i : J) : ∃ e : IntertwiningMap (σ i) (ρ.comp (jF i)), Function.Injective e := by
    let e : IntertwiningMap (σ i) (ρ.comp (jF i)) :=
      ⟨(T i).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
    exact ⟨e, Subtype.val_injective⟩
  have hBZ : (borelConn none) = ⊤ := by
    change (B' none).comap (factorProjection none) = ⊤
    rw [hBZ_top, Subgroup.comap_top]
  have hKZ : (compactConn none) = ⊥ := by
    change (K' none).comap (factorProjection none) = ⊥
    rw [hKZ_bot, MonoidHom.comap_bot]
    exact MonoidHom.ker_eq_bot _ product.center_projection_bijective.1
  have hRotOnPullback (i : J) := by
    have h := hRot i
    rw [← congrFun hKsrc i] at h
    exact h
  choose γ_H end_H hc_H hzero_H hmul_H hper_H hgen_H hγproj hhalf_H hquarter_H hEndGen_H using hRotOnPullback
  let rotation : ∀ (i : Option J), I' i → ℝ → (compactConn i) :=
    Option.rec (fun a ↦ isEmptyElim a) γ_H
  let endR : ∀ (i : Option J), I' i → ↥(cartanConn i) :=
    Option.rec (fun a ↦ isEmptyElim a) end_H
  have hcγ : ∀ (i : Option J) (a : I' i), Continuous (rotation i a) :=
    Option.rec isEmptyElim hc_H
  have hγ₀ : ∀ (i : Option J) (a : I' i), rotation i a 0 = 1 :=
    Option.rec isEmptyElim hzero_H
  have hγmul : ∀ (i : Option J) (a : I' i) (s t : ℝ), rotation i a (s + t) = rotation i a s * rotation i a t :=
    Option.rec (fun a s t ↦ isEmptyElim a) hmul_H
  have hγper : ∀ (i : Option J) (a : I' i), rotation i a (4 * Real.pi) = 1 :=
    Option.rec isEmptyElim hper_H
  have hγgen (i : Option J) : Subgroup.closure (Set.range fun z : I' i × ℝ ↦ rotation i z.1 z.2) = ⊤ := by
    cases i with
    | none =>
      apply top_unique
      intro x _
      have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp (hKZ ▸ x.property))
      rw [hx]
      exact Subgroup.one_mem _
    | some i => exact hgen_H i
  have hend : ∀ (i : Option J) (a : I' i), Subgroup.inclusion (show (cartanConn i) ≤ (compactConn i) from inf_le_right) (endR i a) = rotation i a Real.pi :=
    Option.rec isEmptyElim hhalf_H
  have hgenEnd (i : J) (hinj : Function.Injective (factorProjection (some i))) :
      Subgroup.closure (Set.range (endR (some i))) = ⊤ := by
    let q := (factorProjection (some i)).comp (cartanConn (some i)).subtype
    have hqi : Function.Injective q := hinj.comp (cartanConn (some i)).subtype_injective
    have hq (a : I' (some i)) : q (endR (some i) a) = factorRootHom i a (-1) := by
      change (factorProjection (some i)) ((endR (some i) a : (cartanConn (some i))) : (factorConn (some i))) = _
      have ha := congrArg (fun x : (compactConn (some i)) ↦ (factorProjection (some i)) (x : (factorConn (some i)))) (hend (some i) a)
      exact ha.trans ((hγproj i a Real.pi).trans (congrArg (factorRootHom i a) sl2Rotation_pi))
    have hmapped : (Subgroup.closure (Set.range (endR (some i)))).map q =
        (B' (some i)) ⊓ (K' (some i)) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact (congrArg (fun ff : I' (some i) → H' (some i) ↦ Subgroup.closure (Set.range ff))
        (funext hq)).trans (hEndGen_H i)
    apply top_unique
    intro x _
    have hx : q x ∈ (B' (some i)) ⊓ (K' (some i)) := x.property
    rw [← hmapped] at hx
    obtain ⟨y, hy, h⟩ := Subgroup.mem_map.mp hx
    exact hqi h ▸ hy
  let (i : Option J) : Finite (factorProjection i).ker := product.projection_finite_kernel i
  let (i : J) : Finite (factorCover (some i)).proj.ker := proj_ker_finite (factorCover (some i))
  have liftedR (i : Option J) :=
    exists_leviFactor_inducing_data_of_covering (F := F' i) (J := J' i) (T := W' i)
      (factorProjection i) (product.projection_covering i) (product.projection_surjective i)
      (B' i) (K' i) (m' i) (hm' i) (hret' i) (b' i) (k' i) (hb' i) (hk' i) (hBK' i)
  have liftedF (i : J) :=
    exists_leviFactor_inducing_data_of_covering (F := F' (some i)) (J := J' (some i)) (T := W' (some i))
      (factorCover (some i)).proj (product.full_projection_covering i) (factorCover (some i)).surjective
      (B' (some i)) (K' (some i)) (m' (some i)) (hm' (some i)) (hret' (some i))
      (b' (some i)) (k' (some i)) (hb' (some i)) (hk' (some i)) (hBK' (some i))
  let (i : Option J) : ChartedSpace (F' i) (factorConn i) :=
    localHomeomorphPullbackChartedSpace (V := F' i) (product.projection_covering i).isLocalHomeomorph
  let (i : Option J) : ChartedSpace (J' i) (borelConn i) :=
    localHomeomorphPullbackChartedSpace (V := J' i)
      ((product.projection_covering i).restrictPreimage ((B' i) : Set (H' i))).isLocalHomeomorph
  let (i : Option J) : ChartedSpace (W' i) (compactConn i) :=
    localHomeomorphPullbackChartedSpace (V := W' i)
      ((product.projection_covering i).restrictPreimage ((K' i) : Set (H' i))).isLocalHomeomorph
  let (i : Option J) : LieGroup 𝓘(ℝ, F' i) ∞ (factorConn i) := (liftedR i).1
  let (i : Option J) : LieGroup 𝓘(ℝ, J' i) ∞ (borelConn i) := (liftedR i).2.1
  let (i : Option J) : LieGroup 𝓘(ℝ, W' i) ∞ (compactConn i) := (liftedR i).2.2.1
  let (i : Option J) : CompactSpace (compactConn i) := (liftedR i).2.2.2.1
  let (i : Option J) : Finite ↥(cartanConn i) :=
    finite_comap_of_finite_ker (factorProjection i) (B' i ⊓ K' i)
  have hqB (i : Option J) := localHomeomorphPullback_isLocalDiffeomorph (V := J' i)
    ((product.projection_covering i).restrictPreimage ((B' i) : Set (H' i))).isLocalHomeomorph
  choose m bR kR hm hretR₀ _ hsimplyR _ hbR hkR hBKR using
    (fun i : Option J ↦ (liftedR i).2.2.2.2.2)
  have hretR (i : Option J) :
      (m i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (cartanConn i) :=
    MonoidHom.ext (hretR₀ i)
  let (i : Option J) : ConnectedSpace (m i).ker := by
    let : SimplyConnectedSpace (m i).ker := hsimplyR i
    infer_instance
  let (i : J) : ChartedSpace (F' (some i)) (factorFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := F' (some i))
      (product.full_projection_covering i).isLocalHomeomorph
  let cBF (i : J) : ChartedSpace (J' (some i)) (borelFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := J' (some i))
      ((product.full_projection_covering i).restrictPreimage ((B' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  letI := cBF
  let (i : J) : ChartedSpace (J' (some i)) ↥((B' (some i)).comap (factorCover (some i)).proj) :=
    cBF i
  let (i : J) : ChartedSpace (W' (some i)) (compactFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := W' (some i))
      ((product.full_projection_covering i).restrictPreimage ((K' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  let (i : J) : LieGroup 𝓘(ℝ, F' (some i)) ∞ (factorFull (some i)) := (liftedF i).1
  let (i : J) : LieGroup 𝓘(ℝ, J' (some i)) ∞ (borelFull (some i)) := (liftedF i).2.1
  let (i : J) : LieGroup 𝓘(ℝ, W' (some i)) ∞ (compactFull (some i)) := (liftedF i).2.2.1
  let (i : J) : CompactSpace (compactFull (some i)) := (liftedF i).2.2.2.1
  let finiteF (i : J) : Finite ↥(cartanFull (some i)) :=
    finite_comap_of_finite_ker (factorCover (some i)).proj (B' (some i) ⊓ K' (some i))
  letI := finiteF
  let (i : J) : Finite ↥((factorCover (some i)).preimage ((B' (some i)) ⊓ (K' (some i)))) :=
    finiteF i
  have hqBF (i : J) := localHomeomorphPullback_isLocalDiffeomorph (V := J' (some i))
    ((product.full_projection_covering i).restrictPreimage ((B' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  choose mF bF kF hmF hretF₀ hprojF hsimplyF _ hbF hkF hBKF using
    (fun i : J ↦ (liftedF i).2.2.2.2.2)
  have hretF (i : J) :
      (mF i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (cartanFull (some i)) :=
    MonoidHom.ext (hretF₀ i)
  let hConnF (i : J) : ConnectedSpace (mF i).ker := by
    let : SimplyConnectedSpace (mF i).ker := hsimplyF i
    infer_instance
  letI := hConnF
  have hsγ (i : Option J) (a : I' i) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, W' i) ∞ (rotation i a) :=
    originalLevi_contMDiff_of_oneParameter (rotation i a) (hcγ i a) (hγ₀ i a) (hγmul i a)
  let p := product.multiply
  let u := product.coordinate
  have hp := product.surjective
  have hcover := product.covering
  have hu := product.coordinate_to_total
  have hcomm := product.commute
  have hprod := product.multiply_eq
  have hB := product.borel_preimage
  have hK := product.compact_preimage
  let : Fact (IsOpen (S₀ : Set G₀)) := ⟨product.open_component⟩
  let : LocallyPathConnectedSpace L := product.base_levi_locallyPathConnected
  have hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S₀, (b : G₀) * (s : G₀) = g :=
    exists_borelPreimage_mul_identityComponent_of_coveringMap
      (C.proj.subgroupComap L) product.levi_covering (B.subgroupOf L) hBS
  let : CompleteSpace LeviCompactModel := FiniteDimensional.complete ℝ LeviCompactModel
  let : CompleteSpace E_KC := FiniteDimensional.complete ℝ E_KC
  have hK₀ : ContMDiff 𝓘(ℝ, LeviCompactModel) 𝓘(ℝ, LeviModel) ∞ (K₀).subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (K₀).subtype continuous_subtype_val
  have hK_A : ContMDiff 𝓘(ℝ, LeviCompactModel) 𝓘(ℝ, E_KC) ∞ (fun x : K₀ ↦ k₀A x) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (k₀A)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let pK := factorProductSubgroupMap S₀ K₀ p (compactConn) hK
  let : Module ℝ U := complexModuleReal U
  let : IsScalarTower ℝ ℂ U := complexModuleScalarTower U
  have hℓ (i : Option J) : ContMDiff 𝓘(ℝ, J' i) 𝓘(ℝ, A' i) ∞
      (fun b : (borelConn i) ↦ (ℓConn i b).toAdd) :=
    (hℓ' i).comp (hqB i).contMDiff
  have hℓF (i : J) : ContMDiff 𝓘(ℝ, J' (some i)) 𝓘(ℝ, A' (some i)) ∞
      (fun b : (borelFull (some i)) ↦ (ℓF i b).toAdd) :=
    (hℓ' (some i)).comp (hqBF i).contMDiff
  have hnorm (i : Option J) := vectorCharacter_logarithm_normalization_of_localDiffeomorph
    ((factorProjection i).subgroupComap (B' i)) (hqB i)
    (ℓ' i) (r' i) (hℓ' i) (hsurj' i) (htrace' i)
  have hℓR (i : Option J) :
      (ℓConn i).comp (Subgroup.inclusion (show (cartanConn i) ≤ (borelConn i) from inf_le_left)) = 1 :=
    vectorCharacter_eq_one_of_finite _
  have hℓM : ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 :=
    vectorCharacter_eq_one_of_finite _
  let eA : C.preimage (B ⊓ K) →* ↥((C.preimage B).comap (C.preimage K).subtype) :=
    (i₀A).codRestrict _ (fun x ↦ x.property.1)
  have heA : Function.Surjective eA := fun x ↦ ⟨⟨x.val.val, x.property, x.val.property⟩, Subtype.ext rfl⟩
  have hirrρ : IsIrreducible ρ :=
    (irreducible_comp_surjective_iff eA heA _).mpr hirrκ
  have hzρ : ρ (preimageCover C (B ⊓ K)).z = -1 := by
    apply LinearMap.ext
    intro x
    change κ (i₀A (preimageCover C (B ⊓ K)).z) x = -x
    rw [show i₀A (preimageCover C (B ⊓ K)).z = (preimageCover C K).z from Subtype.ext rfl]
    exact hgenκ x
  let eM : ↥(B₀ ⊓ K₀) ≃* C.preimage (B ⊓ K) :=
    Subgroup.subgroupOfEquivOfLe (show C.preimage (B ⊓ K) ≤ G₀ from Subgroup.comap_mono hML)
  let : IsIrreducible ρ₀ :=
    (irreducible_comp_surjective_iff eM.toMonoidHom eM.surjective ρ).mpr hirrρ
  let : IsIrreducible κ₀ :=
    isIrreducible_of_restriction κ₀ (Subgroup.inclusion inf_le_right : ↥(B₀ ⊓ K₀) →* K₀)
  have hmatchA (i : Option J) (a : I' i) : ∃ j : AmbientRoot,
      (∀ t, kRA i (rotation i a t) = ξ j t) ∨
      (∀ t, kRA i (rotation i a t) = ξ j (-t)) := by
    cases i with
    | none => exact isEmptyElim a
    | some i =>
      let f₀ := factorMap (some i)
      let F := doubleCoverPullbackToTotal C f₀
      let iR := (factorConn (some i)).subtype.comp (compactConn (some i)).subtype
      let iA := (C.preimage K).subtype
      let r (a : I' (some i)) (t : ℝ) := iR (rotation (some i) a t)
      let u (b : AmbientRoot) (t : ℝ) := iA (ξ b t)
      have hquarterR (a b : I' (some i)) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          r b (Real.pi / 2) * r a t * (r b (Real.pi / 2))⁻¹ =
            r ((factorRootSystem i).reflectionPerm b a) (ε * t) := by
        obtain ⟨ε, hε, h⟩ := hquarter_H i a b
        exact ⟨ε, hε, fun t ↦ by simpa only [r, map_mul, map_inv] using congrArg iR (h t)⟩
      have hquarterA (a b : AmbientRoot) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          u b (Real.pi / 2) * u a t * (u b (Real.pi / 2))⁻¹ =
            u (ambientRootSystem.reflectionPerm b a) (ε * t) := by
        obtain ⟨ε, hε, h⟩ := hquarter a b
        exact ⟨ε, hε, fun t ↦ by simpa only [u, map_mul, map_inv] using congrArg iA (h t)⟩
      obtain ⟨b, ε, hε, h⟩ :=
        exists_map_liftedRotation_eq_or_reverse_of_simple (factorRootSystem i) ambientRootSystem (ΔH i)
          C f₀ (factorRootHom i) ambientRootHom (rootMap i) (factorCover (some i)) hC F
          (continuous_snd.comp continuous_subtype_val) (doubleCoverPullback_commutes C f₀)
          (hSL₂ i) r u
          (fun j ↦ (continuous_subtype_val.comp continuous_subtype_val).comp (hcγ (some i) j))
          (fun j ↦ continuous_subtype_val.comp (hcξ j))
          (fun j ↦ (congrArg iR (hγ₀ (some i) j)).trans iR.map_one)
          (fun j ↦ (congrArg iA (hξ₀ j)).trans iA.map_one)
          (hγproj i) hξproj (fun j t ↦ by simp only [u, hξneg, map_inv]) hquarterR hquarterA a
      rcases hε with rfl | rfl
      · exact ⟨b, Or.inl fun t ↦ Subtype.ext (by simpa only [one_mul] using h t)⟩
      · exact ⟨b, Or.inr fun t ↦ Subtype.ext (by simpa only [neg_one_mul] using h t)⟩
  let hκ₀ := hκ.comp k₀A hK_A
  let wR (i : Option J) := (doubleCoverPullbackToTotal C (factorMap i)).comp (factorConn i).subtype
  let jRA (i : Option J) : ↥(cartanConn i) →* C.preimage (B ⊓ K) :=
    (doubleCoverPullbackPreimageToAmbient C (factorMap i) (B ⊓ K)).comp ((factorConn i).subtype.subgroupComap (cartanFull i))
  have hcoordinate (D : Subgroup G₀) (D' : ∀ i, Subgroup (factorConn i))
      (hD : (D.comap S₀.subtype).comap p = Subgroup.pi Set.univ D')
      (i : Option J) (x : D' i) :
      ((factorProductSubgroupMap S₀ D p D' hD (Pi.mulSingle i x) : G₀) : X) =
        wR i (x : factorConn i) := by
    rw [factorProductSubgroupMap_mulSingle_coe_of_coordinate]
    have h := (DFunLike.congr_fun hprod (Pi.mulSingle i (x : factorConn i))).trans
      (MonoidHom.noncommPiCoprod_mulSingle u (hcomm := hcomm) i (x : factorConn i))
    exact (congrArg Subtype.val h).trans (DFunLike.congr_fun (hu i) (x : factorConn i))
  have hkP (i : Option J) (x : compactConn i) : k₀A (pK (Pi.mulSingle i x)) = kRA i x :=
    Subtype.ext (hcoordinate K₀ compactConn hK i x)
  let qR (i : Option J) := (factorMap i).comp (factorProjection i)
  have hqR (i : Option J) (x : (factorConn i)) : qR i x = C.proj (wR i x) :=
    (DFunLike.congr_fun (doubleCoverPullback_commutes C (factorMap i)) (x : (factorFull i))).symm
  have hrot (i : J) (x : C.preimage (B ⊓ K)) (a : I' (some i)) :
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (rotation (some i) a t) * C.proj (x : X) =
        qR (some i) (rotation (some i) a t)) ∨
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (rotation (some i) a t) * C.proj (x : X) =
        qR (some i) (rotation (some i) a (-t))) := by
    have hproj (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (kRA (some i) (rotation (some i) a t)) :=
      hqR (some i) (rotation (some i) a t : (factorConn (some i)))
    obtain ⟨j, h | h⟩ := hmatchA (some i) a
    · have hf (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (ξ j t) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj x j with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf] using hconj t)
      · exact Or.inr (fun t ↦ by simpa only [hf] using hconj t)
    · have hf (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (ξ j (-t)) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj x j with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf] using hconj (-t))
      · exact Or.inr (fun t ↦ by simpa only [hf] using hconj (-t))
  let pB := factorProductSubgroupMap S₀ B₀ p (borelConn) hB
  have hlogProd (i : Option J) (x : (borelConn i)) :
      (ℓ₀ (pB (Pi.mulSingle i x))).toAdd = d' i (ℓConn i x).toAdd := by
    have hpx : (C.proj.comp G₀.subtype).subgroupComap B (pB (Pi.mulSingle i x)) =
        (qR i).subgroupComap B x :=
      Subtype.ext ((congrArg C.proj (hcoordinate B₀ borelConn hB i x)).trans (hqR i x).symm)
    change (ambientLog ((C.proj.comp (G₀).subtype).subgroupComap B (pB (Pi.mulSingle i x)))).toAdd =
      d' i (ℓ' i ((factorProjection i).subgroupComap (B.comap (factorMap i)) x)).toAdd
    rw [hpx]
    exact (hlog' i ((factorProjection i).subgroupComap (B.comap (factorMap i)) x)).symm
  let factorUnitarity (i : J) (compactType : Representation ℂ (compactFull (some i)) (T i).toSubmodule) : Prop :=
    let νF := νV.comp (d' (some i)).toLinearMap
    let P := normalizedPrincipalSeries 𝓘(ℝ, F' (some i)) (borelFull (some i)) (compactFull (some i))
      (mF i) (ℓF i) (σ i) (r' (some i)) νF
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup («R» := ℂ) P.toSubmodule
    IsUnitarizableDistinguishedConstituent P.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' (some i)) (borelFull (some i)) (compactFull (some i))
        (mF i) (ℓF i) (σ i) (r' (some i)) νF) compactType
  have hFactor (i : J) :
      let D := factorCover (some i)
      let νF := νV.comp (d' (some i)).toLinearMap
      ∃ compactType : Representation ℂ (compactFull (some i)) (T i).toSubmodule,
        compactType.comp (Subgroup.inclusion inf_le_right) = σ i ∧
        (ConnectedSpace (factorFull (some i)) → OriginalLeviFullCompactData (EK := W' (some i))
          D (B' (some i)) (K' (some i))
          (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) (σ i) compactType) ∧
        ((∃ s : H' (some i) →* factorFull (some i), Continuous s ∧ D.proj.comp s = MonoidHom.id _) →
          (factorUnitarity i compactType ↔ SphericalPrincipalSeriesUnitarizable (F := F' (some i))
            (B' (some i)) (K' (some i)) (m' (some i)) (ℓ' (some i)) (r' (some i)) νF)) ∧
        ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
          [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
          (τ : Representation ℂ (cartanConn (some i)) W) [IsIrreducible τ],
          (∃ e : IntertwiningMap τ (ρ.comp (jRA (some i))), Function.Injective e) →
          ∃ (compactRep : Representation ℂ (compactConn (some i)) W)
            (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' (some i))) inferInstance compactRep),
          compactRep.comp (Subgroup.inclusion inf_le_right) = τ ∧
          HasRepresentationLevelAtMost inferInstance compactRep hμ
            (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' (some i))) (rotation (some i) a) (hγ₀ (some i) a))
            (1 / 2) ∧
          let P := normalizedPrincipalSeries 𝓘(ℝ, F' (some i)) (borelConn (some i)) (compactConn (some i))
            (m (some i)) (ℓConn (some i)) τ (r' (some i)) νF
          let : AddCommGroup P.toSubmodule := Submodule.addCommGroup («R» := ℂ) P.toSubmodule
          IsUnitarizableDistinguishedConstituent P.toRepresentation
            (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' (some i)) (borelConn (some i)) (compactConn (some i))
              (m (some i)) (ℓConn (some i)) τ (r' (some i)) νF) compactRep ↔ factorUnitarity i compactType := by
    as_aux_lemma =>
      let Pfull := factorFull (some i)
      let Dfull := factorCover (some i)
      let Pconn := factorConn (some i)
      let pR := factorProjection (some i)
      let fF := factorMap (some i)
      let qF := fF.comp Dfull.proj
      let qR := fF.comp pR
      let Bbase := B' (some i)
      let Kbase := K' (some i)
      let H_F := H' (some i)
      let E_F := F' (some i)
      let E_FK := W' (some i)
      let I_F := I' (some i)
      let BF := borelFull (some i)
      let KF := compactFull (some i)
      let MF := cartanFull (some i)
      let BR := borelConn (some i)
      let KR := compactConn (some i)
      let MR := cartanConn (some i)
      let : ConnectedSpace H_F := product.base_connected i
      let : Finite fF.ker := product.base_finite_kernel i
      let : IsIrreducible ρ := hirrρ
      let σF := σ i
      let : IsIrreducible σF := hσ i
      obtain ⟨vF, hvF⟩ := hσemb i
      let iF : MF →* KF := Subgroup.inclusion inf_le_right
      let iR : MR →* KR := Subgroup.inclusion inf_le_right
      let jF := jF i
      let jR := jRA (some i)
      let compactToAmbient := doubleCoverPullbackPreimageToAmbient C fF K
      let kR := kRA (some i)
      let chartKF : ChartedSpace E_FK KF := inferInstance
      let lieKF : LieGroup 𝓘(ℝ, E_FK) ∞ KF := inferInstance
      let chartKR : ChartedSpace E_FK KR := inferInstance
      let lieKR : LieGroup 𝓘(ℝ, E_FK) ∞ KR := inferInstance
      let finiteMF : Finite MF := inferInstance
      let hD := (product.full_projection_covering i).isLocalHomeomorph
      let hsq := hsq i
      let mR := m (some i)
      let connR : ConnectedSpace mR.ker := inferInstance
      let connF : ConnectedSpace (mF i).ker := hConnF i
      let mBase := m' (some i)
      let hmBase := hm' (some i)
      let hretBase := hret' (some i)
      let logBase := ℓ' (some i)
      let ℓR := ℓConn (some i)
      let ℓF := ℓF i
      let hmF := hmF i
      let hretR := hretR (some i)
      let hretF := hretF i
      let mF := mF i
      let rotation := rotation (some i)
      let hsγ := hsγ (some i)
      let hγ₀ := hγ₀ (some i)
      let hγmul := hγmul (some i)
      let hγper := hγper (some i)
      let hγgen := hγgen (some i)
      let endR := endR (some i)
      let hend := hend (some i)
      let hmatch := hmatchA (some i)
      let hrot := hrot i
      let rootsF := r' (some i)
      let d := (d' (some i)).toLinearMap
      let hd := (hD i).1
      let νF := νV.comp d
      have hlogF (x : BF) : d (ℓF x).toAdd = (ambientLog (qF.subgroupComap B x)).toAdd :=
        hlog' (some i) (Dfull.proj.subgroupComap Bbase x)
      have hFK (x : MF) : compactToAmbient (iF x) = i₀A (jF x) := Subtype.ext rfl
      have hRK (x : MR) : kR (iR x) = i₀A (jR x) := Subtype.ext rfl
      let z := (preimageCover Dfull (Bbase ⊓ Kbase)).z
      have hzσ : σF z = -1 := by
        apply LinearMap.ext
        intro x
        apply hvF
        change vF (σF z x) = vF (-x)
        rw [vF.isIntertwining, map_neg]
        change ρ (jF z) (vF x) = -(vF x)
        rw [show jF z = (preimageCover C (B ⊓ K)).z from Subtype.ext rfl, hzρ]
        rfl
      have hps (i : I_F) : ¬ Module.End.HasEigenvalue ((ρ.comp jR) (endR i)) (-1) := by
        change ¬ Module.End.HasEigenvalue (κ (i₀A (jR (endR i)))) (-1)
        rw [← hRK, hend]
        obtain ⟨j, h | h⟩ := hmatch i
        · rw [h]; exact hκend j
        · rw [h, hξneg, hasEigenvalue_inv_neg_one_iff]; exact hκend j
      by_cases hCovered : covered i
      · obtain ⟨eFull, _, _⟩ := (hcases i).2 hCovered
        let : ConnectedSpace Pfull := eFull.symm.surjective.connectedSpace eFull.symm.continuous
        let w := doubleCoverPullbackToTotal C fF
        let : ChartedSpace E_FK (K.comap qF) := chartKF
        let : LieGroup 𝓘(ℝ, E_FK) ∞ (K.comap qF) := lieKF
        let : Finite ↥((B ⊓ K).comap qF) := finiteMF
        let : ChartedSpace E_FK (K.comap qR) := chartKR
        let : LieGroup 𝓘(ℝ, E_FK) ∞ (K.comap qR) := lieKR
        obtain ⟨e, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_connected_equiv
          (ContinuousMulEquiv.refl Pfull)
        let c := e.symm
        have hc (x : Pconn) : c x = (x : Pfull) :=
          (DFunLike.congr_fun he (c x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
        have hproj (x : Pconn) : qF (c x) = qR x := congrArg qF (hc x)
        let cK := coveringPreimageContinuousMulEquiv qR qF c hproj K
        let cM := coveringPreimageContinuousMulEquiv qR qF c hproj (B ⊓ K)
        let rot (i : I_F) (t : ℝ) := cK (rotation i t)
        let endF (i : I_F) := cM (endR i)
        let : CompleteSpace E_FK := FiniteDimensional.complete ℝ E_FK
        have hcK : ContMDiff 𝓘(ℝ, E_FK) 𝓘(ℝ, E_FK) ∞ cK :=
          TauCeti.Lie.contMDiff_of_continuous_monoidHom cK.toMonoidHom cK.continuous
        have hsrot (i : I_F) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E_FK) ∞ (rot i) := hcK.comp (hsγ i)
        have hrot₀ (i : I_F) : rot i 0 = 1 := (congrArg cK (hγ₀ i)).trans cK.map_one
        have hmul (i : I_F) (t z : ℝ) : rot i (t + z) = rot i t * rot i z := by
          exact (congrArg cK (hγmul i t z)).trans (cK.map_mul _ _)
        have hper (i : I_F) : rot i (4 * Real.pi) = 1 := (congrArg cK (hγper i)).trans cK.map_one
        have hgen : Subgroup.closure (Set.range fun x : I_F × ℝ ↦ rot x.1 x.2) = ⊤ := by
          change Subgroup.closure (Set.range (cK.toMonoidHom ∘ fun x : I_F × ℝ ↦ rotation x.1 x.2)) = ⊤
          rw [Set.range_comp, ← MonoidHom.map_closure, hγgen,
            Subgroup.map_top_of_surjective _ cK.surjective]
        have hendF (i : I_F) : iF (endF i) = rot i Real.pi :=
          Subtype.ext (congrArg (fun x : KR ↦ c (x : Pconn)) (hend i))
        have hrotproj (i : I_F) (t : ℝ) : qF (rot i t) = qR (rotation i t) := hproj (rotation i t : Pconn)
        have hrotF (x : C.preimage (B ⊓ K)) (i : I_F) :
            (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i t)) ∨
              (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i (-t))) := by
          simpa only [hrotproj] using hrot x i
        have hcont : Continuous compactToAmbient := by
          apply continuous_induced_rng.mpr
          change Continuous (fun x : KF ↦ ((x : Pfull) : H_F × X).2)
          exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
        have hkF : ContMDiff 𝓘(ℝ, E_FK) 𝓘(ℝ, E_KC) ∞ compactToAmbient :=
          TauCeti.Lie.contMDiff_of_continuous_monoidHom compactToAmbient hcont
        let β : Representation ℂ KF U := κ.comp compactToAmbient
        let hβ := hκ.comp compactToAmbient hkF
        have hrotK (i : I_F) (t : ℝ) : compactToAmbient (rot i t) = kR (rotation i t) :=
          Subtype.ext (congrArg w (hc (rotation i t : Pconn)))
        choose j hj using hmatch
        have hβlevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
          inferInstance κ hκ compactToAmbient hkF j ξ rot (fun a ↦ (hξN a).1) hsrot hξ₀ hrot₀
          (fun i ↦ by simpa only [hrotK] using hj i) (1 / 2) hκlevel
        have hβM : β.comp iF = ρ.comp jF :=
          MonoidHom.ext (fun x ↦ congrArg κ (hFK x))
        let vF' : IntertwiningMap σF (β.comp iF) :=
          ⟨vF.toLinearMap, fun x ↦ by rw [hβM]; exact vF.isIntertwining' x⟩
        have hvF' : Function.Injective vF' := hvF
        obtain ⟨compactType, hη, hηres, hηlevel, _⟩ := exists_compactExtension_of_cartanEmbedding
          iF β hβ rot hsrot hrot₀ hmul hper hgen hβlevel endF hendF σF vF' hvF'
        refine ⟨compactType, hηres, ?_, ?_, ?_⟩
        · intro _
          refine ⟨hzσ, chartKF, lieKF, rot, hrot₀, hη, (fun i ↦ (hsrot i).continuous), ?_, ?_, hηlevel⟩
          · intro i t
            exact congrArg Dfull.proj (hc (rotation i t : Pconn))
          · intro i
            refine ⟨endF i, hendF i, ?_⟩
            have hCartan : jF (endF i) = jR (endR i) :=
              Subtype.ext (congrArg w (hc (endR i : Pconn)))
            have hambient : ¬ Module.End.HasEigenvalue (ρ (jF (endF i))) (-1) := by
              rw [hCartan]
              exact hps i
            intro heig
            obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
            apply hambient
            refine Module.End.hasEigenvalue_of_hasEigenvector
              ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hv₀ (hvF (h.trans vF.map_zero.symm))⟩
            let x : MF := endF i
            have hvσ : σF x v = (-1 : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
            exact (IntertwiningMap.isIntertwining σF (ρ.comp jF) vF x v).symm.trans
              ((congrArg vF hvσ).trans (vF.map_smul _ _))
        · rintro ⟨s, hs, hsproj⟩
          exact (doubleCover_not_exists_continuous_section Dfull (product.full_projection_covering i)
            ⟨⟨s, hs⟩, funext (DFunLike.congr_fun hsproj)⟩).elim
        intro V _ _ _ _ _ τ _ ⟨vR, hvR⟩
        let τ' := τ.comp cM.symm.toMonoidHom
        let : IsIrreducible τ' :=
          (irreducible_comp_surjective_iff cM.symm.toMonoidHom cM.symm.surjective τ).mpr inferInstance
        have hRtoF (x : MF) : jR (cM.symm x) = jF x :=
          Subtype.ext (congrArg w ((hc (c.symm (x : Pfull))).symm.trans (c.apply_symm_apply x)))
        let a : IntertwiningMap τ' (β.comp iF) :=
          ⟨vR.toLinearMap, fun x ↦ by
            rw [hβM]
            have h := vR.isIntertwining' (cM.symm x)
            change vR.toLinearMap.comp (τ (cM.symm x)) =
              (ρ (jR (cM.symm x))).comp vR.toLinearMap at h
            rwa [hRtoF] at h⟩
        obtain ⟨μ', hμ', hres', hμlevel', _⟩ := exists_compactExtension_of_cartanEmbedding
          iF β hβ rot hsrot hrot₀ hmul hper hgen hβlevel endF hendF τ' a hvR
        let compactRep := μ'.comp cK.toMonoidHom
        let hμ := hμ'.comp cK.toMonoidHom hcK
        refine ⟨compactRep, hμ, ?_, ?_, ?_⟩
        · apply MonoidHom.ext
          intro x
          change μ' (cK (iR x)) = τ x
          have hx : cK (iR x) = iF (cM x) := Subtype.ext rfl
          rw [hx, show μ' (iF (cM x)) = τ (cM.symm (cM x)) from DFunLike.congr_fun hres' (cM x),
            cM.symm_apply_apply]
        · exact hasRepresentationLevelAtMost_comp_of_restricted_rotations
            inferInstance μ' hμ' cK.toMonoidHom hcK id rot rotation hsrot hsγ hrot₀ hγ₀
            (fun _ _ ↦ rfl) (1 / 2) hμlevel'
        intro P addP
        let := addP
        have hlog (x : BR) : ℓF (eB x) = ℓR x :=
          congrArg logBase (Subtype.ext (congrArg Dfull.proj (hc (x : Pconn))))
        let : DiscreteTopology MF := Finite.instDiscreteTopology
        let mF' : B.comap qF →* ↥((B ⊓ K).comap qF) := mF
        let mR' : B.comap qR →* ↥((B ⊓ K).comap qR) := mR
        let : ConnectedSpace mF'.ker := connF
        let : ConnectedSpace mR'.ker := connR
        have hcompare :=
          normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
            (FQ := E_F) (FE := E_F) qR qF c hproj (M := B ⊓ K) inf_le_left
            mR' mF' hmF hretR hretF ℓR ℓF hlog τ rootsF νF μ'
        exact hcompare.trans
          (doubleCoverPullback_distinguished_unitarizable_iff_of_cartan_constituents
            (F := E_F) C fF B K (hlift i) mF' hmF hretF ℓF ambientLog d hd hlogF ρ τ' σF μ' compactType
            hμ' hη rot hsrot hrot₀ hmul hper hgen hμlevel' hηlevel hrotF endF rootsF νF
            hendF hres' hηres
            ⟨⟨a.toLinearMap, fun x ↦ by rw [← hβM]; exact a.isIntertwining' x⟩, hvR⟩ ⟨vF, hvF⟩)
      · obtain ⟨s, hs, hsproj⟩ := (hcases i).1 hCovered
        obtain ⟨e, _, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
          Dfull.proj hD s hs hsproj
        have heproj (x : Pconn) : e.symm x = pR x :=
          (DFunLike.congr_fun he (e.symm x)).symm.trans (congrArg pR (e.apply_symm_apply x))
        have hpRi : Function.Injective pR := (funext heproj) ▸ e.symm.injective
        have hsqR (i : I_F) : endR i ^ 2 = 1 := by
          apply Subtype.ext
          apply hpRi
          exact congrArg (fun z : ↥(Bbase ⊓ Kbase) ↦ (z : H_F)) (hsq (pR.subgroupComap (Bbase ⊓ Kbase) (endR i)))
        have htriv := representation_eq_one_of_generated_by_involutions (ρ.comp jR) endR ((hgenEnd i) hpRi) hsqR hps
        have hσtriv (x : MF) (hx : (x : Pfull) ∈ Pconn) : σF x = 1 := by
          let y : MR := ⟨⟨x, hx⟩, x.property⟩
          have hj : jF x = jR y := Subtype.ext rfl
          apply LinearMap.ext
          intro w
          apply hvF
          change vF (σF x w) = vF w
          rw [vF.isIntertwining]
          change ρ (jF x) (vF w) = vF w
          rw [hj, show ρ (jR y) = 1 from htriv y]
          rfl
        let : DiscreteTopology MF := Finite.instDiscreteTopology
        let : LocallyConnectedSpace Pfull := ChartedSpace.locallyConnectedSpace E_F Pfull
        let : Fact (IsOpen (Pconn : Set Pfull)) := ⟨isOpen_connectedComponent⟩
        let qB := Pconn.subtype.subgroupComap BF
        let qM := Pconn.subtype.subgroupComap MF
        let iB : MR →* BR := Subgroup.inclusion (Subgroup.comap_mono inf_le_left)
        have hqB : Continuous qB :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        have hcoord : (mF.comp qB).comp iB = qM := by
          apply MonoidHom.ext
          intro x
          exact DFunLike.congr_fun hretF (qM x)
        have hmR' : qM.comp mR = mF.comp qB :=
          (compactCartanRetraction_comp_eq_of_connected_ker
            mF mR iB hretR qB hqB hmF qM hcoord).symm
        obtain ⟨compactType, hηres, hConnected, hbase⟩ :=
          splitLeviFactor_extendCartan_and_unitarity_iff (F := E_F) Dfull hD s hs hsproj
            Bbase Kbase hsq mF hmF (DFunLike.congr_fun hretF) mR hmR' ℓF (hℓF i)
            (bF i) (kF i) (hBKF i) (hbF i) (hkF i) σF hzσ hσtriv rootsF νF
        refine ⟨compactType, hηres, ?_, ?_, ?_⟩
        · intro hconn
          let := hconn
          exact (doubleCover_not_exists_continuous_section Dfull (product.full_projection_covering i)
            ⟨⟨s, hs⟩, funext (DFunLike.congr_fun hsproj)⟩).elim
        · intro _
          exact hbase (m₀_connected := connR) mBase hmBase hretBase logBase (MonoidHom.ext fun _ ↦ rfl)
        intro V _ _ _ _ _ τ _ ⟨vR, hvR⟩
        let compactRep := Representation.trivial ℂ KR V
        let μ₀ := Representation.trivial ℂ KR ℂ
        let τ₀ := Representation.trivial ℂ MR ℂ
        obtain ⟨hμ, hres, _, ⟨eμ⟩, hlevel⟩ :=
          exists_sphericalCompact_extension_on_selectedCartan 𝓘(ℝ, E_FK) iR jR ρ htriv τ vR hvR
            (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, E_FK)) (rotation a) (hγ₀ a))
        let eτ : Representation.Equiv τ₀ τ :=
          .mk eμ.toLinearEquiv fun x ↦ by
            rw [← hres]
            exact eμ.toIntertwiningMap.isIntertwining' (iR x)
        have hR := normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
          (E := E_F) BR KR MR mR ℓR τ₀ τ μ₀ compactRep eτ eμ rootsF νF
        exact ⟨compactRep, hμ, hres, hlevel.mono (by norm_num), hR.symm.trans hConnected.symm⟩
  choose compactType hη hcompactData hsplitCompare hcompare using hFactor
  let hI := (exists_factorProductCartanMap S₀ B₀ K₀ p (borelConn) (compactConn)
    cartanConn (fun _ ↦ rfl) hB hK)
  let qM := factorProductSubgroupMap S₀ (B₀ ⊓ K₀) p cartanConn hI.choose
  let qi (i : Option J) := qM.comp (MonoidHom.mulSingle (fun j ↦ ↥(cartanConn j)) i)
  have hρcoord (i : Option J) : ρ₀.comp (qi i) = ρ.comp (jRA i) := by
    apply MonoidHom.ext
    intro x
    have hx : eM (qi i x) = jRA i x :=
      Subtype.ext (hcoordinate (B₀ ⊓ K₀) cartanConn hI.choose i x)
    exact congrArg ρ hx
  refine ⟨mF, compactType, hmF, hConnF, hretF, hprojF, hη, ?_, ?_, ?_⟩
  · intro i hconn
    have h : OriginalLeviFullCompactData (EK := W' (some i)) (factorCover (some i))
        (B' (some i)) (K' (some i))
        (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) (σ i) (compactType i) := hcompactData i hconn
    have hrotEq : (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) =
        (fun a t ↦ factorRootHom i a (sl2Rotation t)) :=
      funext fun a ↦ funext (hγproj i a)
    rw [hrotEq] at h
    exact h
  · intro i hs
    exact hsplitCompare i hs
  let jB (i : Option J) : cartanConn i →* borelConn i := Subgroup.inclusion inf_le_left
  let iK (i : Option J) : cartanConn i →* compactConn i := Subgroup.inclusion inf_le_right
  let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
  let P₀ := normalizedPrincipalSeries (VectorChart LeviModel) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ νV
  let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup («R» := ℂ) P₀.toSubmodule
  let d₀ := normalizedPrincipalSeriesLieAction (VectorChart LeviModel) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ νV
  let FullUnitary (i : J) := factorUnitarity i (compactType i)
  let FactorUnitary : Option J → Prop :=
    fun i ↦ i.elim (∀ X : Z, (νV (X : V)).re = 0) FullUnitary
  have hc : pK.comp (MonoidHom.piMap iK) = i₀.comp qM := hI.choose_spec.2.symm
  let hlocK := isLocalHomeomorph_factorProductSubgroupMap S₀ K₀ p compactConn hK
    (inferInstance : Fact (IsOpen (S₀ : Set G₀))).out hcover
  let := localHomeomorphPullbackChartedSpace (V := LeviCompactModel) hlocK
  obtain ⟨hdK, hprojK, hincK, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := LeviModel) (ED := LeviCompactModel) (E' := F') (ED' := W') S₀ K₀ p hcover compactConn hK kR hkR
  have extend :
    ∀ (i : Option J) (τ : FDRep ℂ (cartanConn i)), IsIrreducible τ.ρ →
      (∃ e : IntertwiningMap τ.ρ (ρ₀.comp (qi i)), Function.Injective e) →
      ∃ (compactRep : Representation ℂ (compactConn i) τ)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' i)) inferInstance compactRep),
        compactRep.comp (iK i) = τ.ρ ∧
        HasRepresentationLevelAtMost inferInstance compactRep hμ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' i)) (rotation i a) (hγ₀ i a)) (1 / 2) ∧
        let factorParameter := νV.comp (d' i).toLinearMap
        let P := normalizedPrincipalSeries 𝓘(ℝ, F' i) (borelConn i) (compactConn i) (m i) (ℓConn i) τ.ρ (r' i) factorParameter
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup («R» := ℂ) P.toSubmodule
        let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' i)
          (borelConn i) (compactConn i) (m i) (ℓConn i) τ.ρ (r' i) factorParameter
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP compactRep ↔ FactorUnitary i) := by
    intro i τ hτ hemb
    cases i with
    | none =>
      have hk (x : compactConn none) : (x : factorConn none) = 1 := by
        exact Subgroup.mem_bot.mp
          ((congrArg (fun H : Subgroup (factorConn none) ↦ (x : factorConn none) ∈ H) hKZ).mp x.property)
      let : Subsingleton ↥(compactConn none) := ⟨fun x y ↦ Subtype.ext ((hk x).trans (hk y).symm)⟩
      let : IsIrreducible τ.ρ := hτ
      have hBZ' : Function.Surjective (borelConn none).subtype :=
        fun g ↦ ⟨⟨g, hBZ.symm ▸ Subgroup.mem_top g⟩, rfl⟩
      obtain ⟨hμ, hres, hlevel, hunit⟩ :=
        splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
          (E := F' none) (borelConn none) (compactConn none) hBZ' (m none) (ℓConn none) (hℓ none) (hnorm none).1 τ.ρ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' none)) (rotation none a) (hγ₀ none a))
          (νV.comp (d' none).toLinearMap)
      exact ⟨Representation.trivial ℂ (compactConn none) τ, hμ, hres, hlevel.mono (by norm_num), hunit⟩
    | some i =>
      let : IsIrreducible τ.ρ := hτ
      have hEmb := congrArg (fun σ₀ : Representation ℂ (cartanConn (some i)) U ↦
        ∃ e : IntertwiningMap τ.ρ σ₀, Function.Injective e) (hρcoord (some i))
      exact hcompare i τ.ρ (hEmb.mp hemb)
  let : Nontrivial κ₀.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K₀) κ₀.asModule
  let : Nontrivial U := κ₀.asModuleEquiv.symm.toEquiv.nontrivial
  choose s hrot using fun x : (Σ i, I' i) ↦ hmatchA x.1 x.2
  obtain ⟨δ, hδ, hπ, u, v, hvu⟩ :=
    exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback qM ρ₀
  have hemb (i : Option J) : ∃ l : IntertwiningMap (δ i).ρ (ρ₀.comp (qi i)), Function.Injective l :=
    exists_cartanFactorEmbedding_of_piTensor_summand δ hδ qM ρ₀ u hvu.injective i
  choose compactRep hμ hres hlevel hFactorUnitary using fun i ↦ extend i (δ i) (hδ i) (hemb i)
  let σ i := normalizedInducingRepresentation (m i) (ℓConn i) (δ i).ρ (r' i)
    (νV.comp (d' i).toLinearMap)
  let P i := normalizedPrincipalSeries 𝓘(ℝ, F' i) (borelConn i) (compactConn i)
    (m i) (ℓConn i) (δ i).ρ (r' i) (νV.comp (d' i).toLinearMap)
  let : ∀ i, AddCommGroup (P i).toSubmodule :=
    fun i ↦ Submodule.addCommGroup («R» := ℂ) (P i).toSubmodule
  let dF i := differentiatedInducedAction (I := 𝓘(ℝ, F' i)) (compactConn i).subtype (borelConn i).subtype (σ i)
  let (i : Option J) : IsIrreducible (δ i).ρ := hδ i
  have hκ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, LeviCompactModel)) inferInstance κ₀ :=
    smoothFiniteRepresentation_change_realScalars inferInstance κ₀ hκ₀
  have hκv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance κ₀
    (LinearEquiv.refl ℂ U)).mp hκ'
  obtain ⟨_, _, hmult, hD⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    ρ₀ κ₀ hκv rfl r₀ νV
  obtain ⟨O, _, hO⟩ := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    ρ₀ κ₀ hκ' rfl r₀ νV
  have hF (i : Option J) : HasDistinguishedJointTypeSubquotient
      (compactRep i) (P i).toRepresentation (dF i) := by
    have hμ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' i)) inferInstance (compactRep i) :=
      smoothFiniteRepresentation_change_realScalars inferInstance (compactRep i) (hμ i)
    have hμv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (compactRep i)
      (LinearEquiv.refl ℂ (δ i))).mp hμ'
    exact (normalizedPrincipalSeries_properties_of_cartan_retraction
      (borelConn i) (compactConn i) (cartanConn i) rfl (m i) (ℓConn i) (hm i) (hℓ i)
      (DFunLike.congr_fun (hretR i)) (hℓR i) (bR i) (kR i) (hBKR i) (hbR i) (hkR i)
      ((δ i).ρ) (compactRep i) hμv (hres i) (r' i) (νV.comp (d' i).toLinearMap)).2.2.2
  have hσ (i : Option J) :
      letI := complexModuleReal (δ i)
      letI := complexModuleScalarTower (δ i)
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, J' i)) inferInstance (σ i) := by
    let : DiscreteTopology (cartanConn i) := Finite.instDiscreteTopology
    have hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, J' i)) inferInstance (σ i) :=
      (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (σ i)
        (LinearEquiv.refl ℂ (δ i))).mpr
        (contMDiff_normalizedInducingRepresentation 𝓘(ℝ, J' i) (m i) (ℓConn i) ((δ i).ρ)
          (r' i) (νV.comp (d' i).toLinearMap) (hm i) (hℓ i))
    exact smoothFiniteRepresentation_change_realScalars inferInstance (σ i) hs
  let hOpen := (inferInstance : Fact (IsOpen (S₀ : Set G₀))).out
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap S₀ B₀ p borelConn hB hOpen hcover
  have hqB : (Subgroup.inclusion inf_le_left).comp qM = pB.comp (MonoidHom.piMap jB) :=
    hI.choose_spec.1
  let mProd := MonoidHom.piMap m
  let kerMap : (∀ i, (m i).ker) → mProd.ker := fun x ↦
    ⟨fun i ↦ x i, funext (fun i ↦ (x i).property)⟩
  have hkerMap : Function.Surjective kerMap := fun x ↦
    ⟨fun i ↦ ⟨x.val i, congrFun (show mProd x.val = 1 from x.property) i⟩, rfl⟩
  let : ConnectedSpace mProd.ker :=
    hkerMap.connectedSpace ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _)
  have hretProd : mProd.comp (MonoidHom.piMap jB) = MonoidHom.id (∀ i, cartanConn i) :=
    MonoidHom.ext fun x ↦ funext fun i ↦ DFunLike.congr_fun (hretR i) (x i)
  have hMprod : (m₀.comp pB).comp (MonoidHom.piMap jB) = qM := by
    apply MonoidHom.ext
    intro x
    change m₀ (pB (MonoidHom.piMap jB x)) = qM x
    rw [← DFunLike.congr_fun hqB x, hret₀]
  have hmProd := compactCartanRetraction_comp_eq_of_connected_ker
    m₀ mProd (MonoidHom.piMap jB) hretProd pB hlocB.continuous hm₀ qM hMprod
  have hlogAdd (b : ∀ i, borelConn i) : (ℓ₀ (pB b)).toAdd = ∑ i, d' i (ℓConn i (b i)).toAdd :=
    (vectorCharacter_pi_toAdd (ℓ₀.comp pB) b).trans
      (Finset.sum_congr rfl fun i _ ↦ hlogProd i (b i))
  let := localHomeomorphPullbackChartedSpace (V := LeviBorelModel) hlocB
  let := localHomeomorphPullback_lieGroup (V := LeviBorelModel) pB hlocB
  obtain ⟨hdB, hprojB, hincB, _, _⟩ := covering_product_subgroup_smooth_factor_maps
    (E := LeviModel) (ED := LeviBorelModel) (E' := F') (ED' := J') S₀ B₀ p hcover borelConn hB bR hbR
  have hr := positiveRootSum_restrict_of_product_covering_logarithmic_traces
    pB hdB hprojB hincB (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓConn i b).toAdd)
    hℓ₀ hℓ d' hlogProd r₀ r' (fun i ↦ (hnorm i).1) htrace (fun i ↦ (hnorm i).2)
  let cartanTensor := externalPiTensorProduct (fun i ↦ (δ i).ρ)
  let : IsSimpleModule ℂ[∀ i, cartanConn i] cartanTensor.asModule := (irreducible_iff_isSimpleModule_asModule cartanTensor).mp hπ
  let : Nontrivial cartanTensor.asModule := IsSimpleModule.nontrivial ℂ[∀ i, cartanConn i] cartanTensor.asModule
  let : Nontrivial (⨂[ℂ] i, δ i) := cartanTensor.asModuleEquiv.symm.toEquiv.nontrivial
  let σ₀ := normalizedInducingRepresentation m₀ ℓ₀ ρ₀ r₀ νV
  obtain ⟨j, rCartan, hj, _, hRetract⟩ :=
    exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
      m₀ m ℓ₀ ℓConn ρ₀ (fun i ↦ (δ i).ρ) r₀ r' νV pB qM (fun i ↦ (d' i).toLinearMap) (DFunLike.congr_fun hmProd) hlogAdd hr u v hvu
  let π := externalPiTensorProduct compactRep
  let iKProd := MonoidHom.piMap iK
  have hCartanK : π.comp iKProd = cartanTensor :=
    congrArg externalPiTensorProduct (funext hres)
  let aCartan : IntertwiningMap (π.comp iKProd) (ρ₀.comp qM) :=
    ⟨u.toLinearMap, fun x ↦ by rw [hCartanK]; exact u.isIntertwining' x⟩
  let : IsIrreducible (π.comp iKProd) := hCartanK.symm ▸ hπ
  let I_K := 𝓘(ℝ, LeviCompactModel)
  let I_F (i : Option J) := 𝓘(ℝ, W' i)
  let ω (j : Σ i, I' i) (t : ℝ) := MonoidHom.mulSingle (fun i ↦ ↥(compactConn i)) j.1 (rotation j.1 j.2 t)
  let hω₀ (j : Σ i, I' i) : ω j 0 = 1 :=
    (congrArg (MonoidHom.mulSingle _ j.1) (hγ₀ j.1 j.2)).trans (map_one _)
  have hωSmooth (j : Σ i, I' i) : ContMDiff 𝓘(ℝ, ℝ) I_K ∞ (ω j) :=
    (hincK j.1).comp (hsγ j.1 j.2)
  have hωMul (j : Σ i, I' i) (x y : ℝ) : ω j (x + y) = ω j x * ω j y := by
    simp only [ω, hγmul, map_mul]
  have hωPeriod (j : Σ i, I' i) : ω j (4 * Real.pi) = 1 :=
    (congrArg (MonoidHom.mulSingle _ j.1) (hγper j.1 j.2)).trans (map_one _)
  let W := ⨂[ℂ] i, δ i
  let F := Fin (Module.finrank ℂ W) → ℂ
  let e : W ≃ₗ[ℂ] F := (Module.finBasis ℂ W).equivFun
  let : Module ℝ W := complexModuleReal W
  let : IsScalarTower ℝ ℂ W := complexModuleScalarTower W
  let : NormedAddCommGroup W := NormedAddCommGroup.induced W F e.toAddMonoidHom e.injective
  let : NormedSpace ℂ W := NormedSpace.induced ℂ W F e.toLinearMap
  let : NormedSpace ℝ W := NormedSpace.induced ℝ W F (e.toLinearMap.restrictScalars ℝ)
  have hπSmooth := isSmoothFiniteRepresentation_externalPiTensorProduct I_K I_F hprojK compactRep hμ
  have hπLevel (j : Σ i, I' i) (z : ℂ)
      (hz : (imaginaryFiniteRepresentationDifferential inferInstance π hπSmooth
        (rootCompactGenerator (I := I_K) (ω j) (hω₀ j))).HasEigenvalue z) : ‖z‖ ≤ 1 / 2 := by
    apply (hlevel j.1).2 j.2 z
    let i := j.1
    let Rest := ({i}ᶜ : Set (Option J))
    let U := ⨂[ℂ] k : Rest, δ k
    let B := Module.finBasis ℂ U
    let e₀ := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ (fun k ↦ ↥(δ k)) i
    let e₁ := TensorProduct.equivFinsuppOfBasisLeft (N := ↥(δ i)) B
    let e := e₀.trans e₁
    let F a := (Finsupp.lapply a).comp e.toLinearMap
    apply hasEigenvalue_of_intertwining_coordinates _ _ e _ hz
    intro v a
    have h (t : ℝ) (y : W) : F a (π (ω j t) y) = compactRep i (rotation i j.2 t) (F a y) := by
      let r := rotation i j.2 t
      have hrest : (fun k : Rest ↦ Pi.mulSingle i r k) = 1 := by
        funext k
        simp only [Pi.mulSingle_eq_of_ne k.property, Pi.one_apply]
      have h₀ := (externalPiTensorProduct_splitFactorEquiv compactRep i).toIntertwiningMap.isIntertwining _ _
        (Pi.mulSingle i r) y
      change e₀ (π (ω j t) y) = TensorProduct.map
        (externalPiTensorProduct (fun k : Rest ↦ compactRep k) (fun k : Rest ↦ Pi.mulSingle i r k))
        (compactRep i (Pi.mulSingle i r i)) (e₀ y) at h₀
      rw [hrest, Pi.mulSingle_eq_same, map_one] at h₀
      change e₁ (e₀ (π (ω j t) y)) a = compactRep i r (e₁ (e₀ y) a)
      rw [h₀]
      generalize e₀ y = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
      | tmul x y => simp only [TensorProduct.map_tmul, Module.End.one_apply, e₁,
          TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves inferInstance inferInstance
      π (compactRep i) hπSmooth (hμ i) (ω j) (rotation i j.2) (hωSmooth j) (hsγ i j.2) (hω₀ j) (hγ₀ i j.2)
      (F a) h v
  have hκPiLevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ (k₀A.comp pK) (hK_A.comp hdK.contMDiff) s ξ ω
    (fun a ↦ (hξN a).1) hωSmooth hξ₀ hω₀
    (fun j ↦ by simpa only [MonoidHom.comp_apply, ω, hkP] using hrot j)
    (1 / 2) hκlevel
  have hTensorEndpoints (j : Σ i, I' i) (v : ⨂[ℂ] i, δ i) :
      aCartan (π (ω j Real.pi) v) = (κ₀.comp pK) (ω j Real.pi) (aCartan v) := by
    let z := Pi.mulSingle j.1 (endR j.1 j.2)
    have hz : iKProd z = ω j Real.pi :=
      ((Pi.mulSingle_op (fun i ↦ iK i) (fun i ↦ (iK i).map_one) j.1 (endR j.1 j.2)).symm).trans
        (congrArg (Pi.mulSingle j.1) (hend j.1 j.2))
    rw [← hz]
    change aCartan ((π.comp iKProd) z v) = κ₀ (pK (iKProd z)) (aCartan v)
    exact (aCartan.isIntertwining _ _ z v).trans
      (congrArg (fun k : K₀ ↦ κ₀ k (aCartan v)) (DFunLike.congr_fun hc z).symm)
  have hbTensorEquiv := intertwines_of_pseudospherical_rotation_endpoints inferInstance inferInstance
    π (κ₀.comp pK) hπSmooth (hκ₀.comp pK hdK.contMDiff) ω hωSmooth hω₀ hωMul hωPeriod
    hπLevel hκPiLevel.2 (closure_piCompactRotations_eq_top rotation hγgen) aCartan.toLinearMap hTensorEndpoints
  let bTensor : IntertwiningMap π (κ₀.comp pK) := ⟨aCartan.toLinearMap, fun k ↦ LinearMap.ext (hbTensorEquiv k)⟩
  have hbTensor : Function.Injective bTensor := hvu.injective
  have hCartan (i : Option J) : (σ i).comp (jB i) = (δ i).ρ := by
    change (normalizedInducingRepresentation (m i) (ℓConn i) (δ i).ρ (r' i)
      (νV.comp (d' i).toLinearMap)).comp (jB i) = (δ i).ρ
    rw [normalizedInducingRepresentation_comp _ _ _ _ _ _ (hℓR i),
      hretR i, MonoidHom.comp_id]
  let σₚ := externalPiTensorProduct σ
  have hC : σₚ.comp (MonoidHom.piMap jB) = π.comp iKProd :=
    (congrArg externalPiTensorProduct (funext hCartan)).trans hCartanK.symm
  have hσₚ := isSmoothFiniteRepresentation_externalPiTensorProduct 𝓘(ℝ, LeviBorelModel)
    (fun i ↦ 𝓘(ℝ, J' i)) hprojB σ hσ
  have hU : IsUnitarizableDistinguishedConstituent P₀.toRepresentation d₀ κ₀ ↔
      ∀ i, IsUnitarizableDistinguishedConstituent (P i).toRepresentation (dF i) (compactRep i) :=
    isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
      (E₀ := LeviModel) (Eᵦ := LeviBorelModel) (Eₖ := LeviCompactModel) (E' := F') (Eᵦ' := J') (Eₖ' := W')
      B₀ K₀ S₀ hK₀ hBS p hp hcover borelConn compactConn cartanConn (fun _ ↦ rfl) hB hK bR kR hBKR hbR hkR
      σ₀ κ₀ hκ' σ compactRep σₚ (Representation.Equiv.refl _) π (Representation.Equiv.refl _) j rCartan bTensor O
      (smoothFiniteRepresentation_change_realScalars inferInstance σₚ hσₚ)
      (smoothFiniteRepresentation_change_realScalars inferInstance π hπSmooth)
      hC hRetract hbTensor hj hO hD hmult hF
  refine hU.trans ⟨?_, ?_⟩
  · intro h
    exact ⟨(hFactorUnitary none).mp (h none), fun i ↦ (hFactorUnitary (some i)).mp (h (some i))⟩
  · intro h i
    exact (hFactorUnitary i).mpr (i.rec h.1 h.2)

end Langlands.RealCoveringGroups
