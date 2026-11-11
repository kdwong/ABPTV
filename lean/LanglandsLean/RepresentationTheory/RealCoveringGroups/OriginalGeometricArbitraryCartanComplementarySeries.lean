import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSimpleReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleQuarterRotationWord
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedCartanParameterFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCompatibleCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverFullSphericalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCommonBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries

/-!
# The original geometric families under arbitrary prescribed Cartan maps

Choose each original geometric family once, before the prescribed local
Lie equivalence. An actual original simple quarter-rotation word corrects
the target chamber. Original reflection invariance removes its exact
inverse parameter factor, leaving the originally prescribed dual map.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option diagnostics false
set_option cleanup.letToHave true

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

open scoped Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] originalAlgebraicCoverTopologicalGroup
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] IsUnitarizableDistinguishedConstituent

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)


-- Expand local definitions when closing an auxiliary theorem. The resulting theorem is
-- submitted to the ordinary kernel by Lean.Meta.mkAuxTheorem.
elab "as_zeta_aux_lemma" " => " s:tacticSeq : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let remaining ← Lean.Elab.Tactic.run goal (Lean.Elab.Tactic.evalTactic s)
    unless remaining.isEmpty do
      throwError "The auxiliary theorem has unproved goals."
    let proof ← Lean.instantiateMVars (Lean.mkMVar goal)
    let proof ← Lean.Meta.mkAuxTheorem (← goal.getType) proof (zetaDelta := true)
    goal.assign proof

/-- Membership in the complementary series is unitarizability of the prescribed constituent.

-/
private theorem mem_complementarySeries_iff
    {A K L U : Type*} [AddCommGroup A] [Module ℝ A]
    [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U]
    {W : (A →ₗ[ℝ] ℂ) → Type*}
    [∀ ν, AddCommGroup (W ν)] [∀ ν, Module ℂ (W ν)]
    (mu : Representation ℂ K U)
    (r : ∀ ν, Representation ℂ K (W ν))
    (d : ∀ ν, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (W ν))
    (ν : A →ₗ[ℝ] ℂ) :
    ν ∈ distinguishedComplementarySeries mu r d ↔
      IsUnitarizableDistinguishedConstituent (K := K) (V := W ν)
        (L := L) (U := U) (r ν) (d ν) mu := Iff.rfl

set_option maxHeartbeats 8000000 in
private abbrev originalGeometricCartanComparisonStatement : Prop :=
  ∀
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    (hT₁ : IsGeometricMaximalTorus ℝ ℂ G₁ T₁)
    (hT₂ : IsGeometricMaximalTorus ℝ ℂ G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S)))
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hTB₁ : T₁ ≤ B₁) (hTB₂ : T₂ ≤ B₂)
    (ϑ₁ : G₁ ⟶ G₁) (ϑ₂ : G₂ ⟶ G₂)
    (hϑ₁ : ϑ₁ ≫ ϑ₁ = 𝟙 G₁) (hϑ₂ : ϑ₂ ≫ ϑ₂ = 𝟙 G₂)
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (hreal₁ : ∀ x, θ₁ x = x ≫ ϑ₁.hom.hom)
    (hreal₂ : ∀ x, θ₂ x = x ≫ ϑ₂.hom.hom)
    (hc₁ : @IsCompact (points ℝ G₁.X.left ℂ) (complexPointsTopology G₁.X.left)
      {z | z ≫ ϑ₁.hom.hom = points.map ℝ G₁.X.left Complex.conjAe.toAlgHom z})
    (hc₂ : @IsCompact (points ℝ G₂.X.left ℂ) (complexPointsTopology G₂.X.left)
      {z | z ≫ ϑ₂.hom.hom = points.map ℝ G₂.X.left Complex.conjAe.toAlgHom z})
    (hA₁ : borelThetaIntersection θ₁ (subgroupSchemePoints G₁ B₁ pt) =
      subgroupSchemePoints G₁ T₁ pt)
    (hA₂ : borelThetaIntersection θ₂ (subgroupSchemePoints G₂ B₂ pt) =
      subgroupSchemePoints G₂ T₂ pt),
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
    let : IsClosedImmersion B₁.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
    let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
    let K₂ := cartanFixedSubgroup θ₂
    letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
    let M₁ := compactCartanIntersection θ₁ Q₁
    let M₂ := compactCartanIntersection θ₂ Q₂
    let i₁ : (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map B₁.arrow).app (op pt)).hom
    let i₂ : (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map B₂.arrow).app (op pt)).hom
    let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map T₁.arrow).app (op pt)).hom
    let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map T₂.arrow).app (op pt)).hom
    let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
    let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
    ∃ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (hCartan₁ : a₁.IsCartanSubalgebra)
      (a₂ : LieSubalgebra ℝ (Tangent G₂)) (hCartan₂ : a₂.IsCartanSubalgebra),
      let := hCartan₁
      let := hCartan₂
      ∃ (H₁ : a₁) (H₂ : a₂) (c₁ : a₁ ≃ₗ[ℝ] Model A₁) (c₂ : a₂ ≃ₗ[ℝ] Model A₂)
        (m₁ : Q₁ →* M₁) (m₂ : Q₂ →* M₂)
        (log₁ : Q₁ →* Multiplicative (Model A₁))
        (log₂ : Q₂ →* Multiplicative (Model A₂))
        (s₁ : A₁ ⟶ C₁) (p₁ : C₁ ⟶ A₁) (s₂ : A₂ ⟶ C₂) (p₂ : C₂ ⟶ A₂),
        (∀ α : a₁.root, α.1 H₁ ≠ 0) ∧ (∀ α : a₂.root, α.1 H₂ ≠ 0) ∧
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).toLinearMap.range = a₁.toSubmodule ⊔
            (⨆ α : {α : a₁.root // 0 < α.1 H₁},
              (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).toLinearMap.range = a₂.toSubmodule ⊔
            (⨆ α : {α : a₂.root // 0 < α.1 H₂},
              (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) ∧
        s₁ ≫ B₁.arrow = T₁.arrow ∧ s₁ ≫ p₁ = 𝟙 A₁ ∧
        s₂ ≫ B₂.arrow = T₂.arrow ∧ s₂ ≫ p₂ = 𝟙 A₂ ∧
        (∀ x : pt ⟶ C₁.X, (m₁ (i₁.rangeRestrict x) : pt ⟶ G₁.X) *
          j₁ (lieGroupExp (I := Chart A₁) (cT₁.symm (log₁ (i₁.rangeRestrict x)).toAdd)) =
            j₁ (x ≫ p₁.hom.hom)) ∧
        (∀ x : pt ⟶ C₂.X, (m₂ (i₂.rangeRestrict x) : pt ⟶ G₂.X) *
          j₂ (lieGroupExp (I := Chart A₂) (cT₂.symm (log₂ (i₂.rangeRestrict x)).toAdd)) =
            j₂ (x ≫ p₂.hom.hom)) ∧
        (∀ X : Tangent A₁, (c₁.symm (cT₁ X) : Tangent G₁) =
          LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁ X) ∧
        (∀ X : Tangent A₂, (c₂.symm (cT₂ X) : Tangent G₂) =
          LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂ X) ∧
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap₀ : a₁.map e₀.toLieHom = a₂),
            let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
            let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
              (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
            let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
              (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
            let P := fun (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν
            let Q := fun (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν
            let : ∀ (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ),
                AddCommGroup (P δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₁.subtype
                  (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                (P δ ν).toSubmodule
            let : ∀ (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ),
                AddCommGroup (Q δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₂.subtype
                  (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                (Q δ ν).toSubmodule
            let C₁ := fun (δ : Representation ℂ M₁ ℂ) («μ» : Representation ℂ K₁ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₁) (L := Tangent G₁)
                (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ (P δ ν).toSubmodule)
                «μ» (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₁)
                    (W := Representation.coindV Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                    (ρ := (Representation.coind Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν)).comp K₁.subtype)
                    (P δ ν))
                (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₁)
                  Q₁ K₁ m₁ log₁ δ roots₁ ν)
            let C₂ := fun (δ : Representation ℂ M₂ ℂ) («μ» : Representation ℂ K₂ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₂) (L := Tangent G₂)
                (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ (Q δ ν).toSubmodule)
                «μ» (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₂)
                    (W := Representation.coindV Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                    (ρ := (Representation.coind Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν)).comp K₂.subtype)
                    (Q δ ν))
                (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₂)
                  Q₂ K₂ m₂ log₂ δ roots₂ ν)
            C₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ) =
              (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                C₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ) ∧
            ∀ (δ₁ : Representation ℂ M₁ ℂ) (δ₂ : Representation ℂ M₂ ℂ),
              (∀ x : M₁, (x : pt ⟶ G₁.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₁.X) → δ₁ x = 1) →
              (∀ x : M₂, (x : pt ⟶ G₂.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₂.X) → δ₂ x = 1) →
              ∃ (μ₁ : Representation ℂ K₁ ℂ) (μ₂ : Representation ℂ K₂ ℂ),
                μ₁.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) = δ₁ ∧
                μ₂.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) = δ₂ ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)).comap K₁.subtype,
                  μ₁ (x : K₁) = 1) ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)).comap K₂.subtype,
                  μ₂ (x : K₂) = 1) ∧
                C₁ δ₁ μ₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                  C₂ δ₂ μ₂ 

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 12000000 in
private theorem originalGeometricCartanComparisonProof :
    originalGeometricCartanComparisonStatement := by
  unfold originalGeometricCartanComparisonStatement
  intro G₁ G₂ _ _ _ _ _ _ T₁ B₁ T₂ B₂ hT₁ hT₂ hSplit₁ hSplit₂ hB₁ hB₂ hTB₁ hTB₂ ϑ₁ ϑ₂ hϑ₁ hϑ₂ θ₁ θ₂ hreal₁ hreal₂ hc₁ hc₂ hA₁ hA₂
  classical
  let A₁ := (T₁ : Grp (Over S))
  let A₂ := (T₂ : Grp (Over S))
  let C₁ := (B₁ : Grp (Over S))
  let C₂ := (B₂ : Grp (Over S))
  let Q₁ := subgroupSchemePoints G₁ B₁ pt
  let Q₂ := subgroupSchemePoints G₂ B₂ pt
  let K₁ := cartanFixedSubgroup θ₁
  letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
  let K₂ := cartanFixedSubgroup θ₂
  letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
  let M₁ := compactCartanIntersection θ₁ Q₁
  let M₂ := compactCartanIntersection θ₂ Q₂
  have hBclosed₁ := isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
  have hBclosed₂ := isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
  let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
  let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
  let : IsClosedImmersion B₁.arrow.hom.hom.left := hBclosed₁
  let : IsClosedImmersion B₂.arrow.hom.hom.left := hBclosed₂
  let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
  let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
  let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
  let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
  let : Smooth A₁.X.hom := hSplit₁.smooth
  let : Smooth A₂.X.hom := hSplit₂.smooth
  let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
  let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
  let : GeometricallyConnected C₁.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).2
  let : GeometricallyConnected C₂.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).2
  let : CompleteSpace (Model G₁) := FiniteDimensional.complete ℝ (Model G₁)
  let : CompleteSpace (Model G₂) := FiniteDimensional.complete ℝ (Model G₂)
  dsimp only
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← goal.getType
    let (_, nextGoal) ← goal.generalize #[{
      expr := target, xName? := some `comparisonGoal, hName? := some `hComparisonGoal }]
    Lean.Elab.Tactic.replaceMainGoal [nextGoal]
  choose nK₁ cK₁ hLK₁ hcompact₁ nB₁ cB₁ hLB₁ hs₁ hi₁ hK₁ a₁ hCartan₁ htri₁ eT₁ φ₁ rot₁ f₁ heT₁
      hinv₁ ha₁ hab₁ hφ₁ hrot₁ hf₁ hdf₁ nR₁ R₁ hR₁ hRi₁ hRθ₁ H₁ s₁ p₁ hH₁ hreg₁ hsB₁ hsp₁ m₁
      log₁ c₁ positive₁ hm₁ hlog₁ hmcomp₁ hret₁ hcontract₁ hsim₁ hlocal₁ hfinite₁ hsquare₁
      hmeet₁ hfactor₁ hBi₁ hQimage₁ hCimage₁ hc₁ hpositive₁ hexp₁ hposcomp₁ hlogCartan₁ b₁ k₁
      hbs₁ hks₁ hbk₁ honK₁ hrestriction₁ hext₁ using
    exists_original_geometric_spherical_data G₁ T₁ B₁ hT₁ hSplit₁ hB₁ hTB₁
      ϑ₁ hϑ₁ θ₁ hreal₁ hc₁ hA₁
  as_zeta_aux_lemma =>
    let := cK₁
    let := hLK₁
    let := hcompact₁
    let := cB₁
    let := hLB₁
    let := hCartan₁
    let := htri₁
    let : SimplyConnectedSpace m₁.ker := hsim₁
    let : LocallyPathConnectedSpace m₁.ker := hlocal₁
    have hrad₂ := (exists_original_algebraic_cartan_realization
      G₂ ϑ₂ hϑ₂ θ₂ hreal₂ hc₂).1
    choose nK₂ cK₂ hLK₂ hcompact₂ nB₂ cB₂ hLB₂ hs₂ hi₂ hK₂ a₂ hCartan₂ htri₂ eT₂ φ₂ rot₂ f₂ heT₂
        hinv₂ ha₂ hab₂ hφ₂ hrot₂ hf₂ hdf₂ hrootRotation₂ hsum₂ nR₂ R₂ hR₂ hRi₂ hRθ₂ H₂ s₂ p₂ hH₂
        hreg₂ hsB₂ hsp₂ m₂ log₂ c₂ positive₂ hm₂ hlog₂ hmcomp₂ hret₂ hcontract₂ hsim₂ hlocal₂
        hfinite₂ hsquare₂ hmeet₂ hfactor₂ hBi₂ hQimage₂ hCimage₂ hc₂ hpositive₂ hexp₂ hposcomp₂
        hlogCartan₂ hreflection₂ b₂ k₂ hbs₂ hks₂ hbk₂ honK₂ hrestriction₂ hext₂ using
      exists_original_geometric_simple_reflection_unitarity G₂ T₂ B₂ hT₂ hSplit₂ hB₂ hTB₂
        ϑ₂ hϑ₂ θ₂ hreal₂ hc₂ hA₂
    apply Eq.mp hComparisonGoal
    as_zeta_aux_lemma =>
      let := cK₂
      let := hLK₂
      let := hcompact₂
      let := cB₂
      let := hLB₂
      let := hCartan₂
      let := htri₂
      let : HasCentralRadical ℝ (Tangent G₂) := hrad₂
      let : SimplyConnectedSpace m₂.ker := hsim₂
      let : LocallyPathConnectedSpace m₂.ker := hlocal₂
      let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) := ((yonedaGrp.map T₁.arrow).app (op pt)).hom
      let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) := ((yonedaGrp.map T₂.arrow).app (op pt)).hom
      have hrangeT₁ : (LieGroups.homLieDifferential
          (I := Chart A₁) (J := Chart G₁) j₁).toLinearMap.range = a₁.toSubmodule := by
        ext X
        constructor
        · rintro ⟨Y, rfl⟩
          exact (heT₁ Y) ▸ (eT₁ Y).property
        · intro hX
          obtain ⟨Y, hY⟩ := eT₁.surjective ⟨X, hX⟩
          exact ⟨Y, (heT₁ Y).symm.trans (congrArg Subtype.val hY)⟩
      have hrangeT₂ : (LieGroups.homLieDifferential
          (I := Chart A₂) (J := Chart G₂) j₂).toLinearMap.range = a₂.toSubmodule := by
        ext X
        constructor
        · rintro ⟨Y, rfl⟩
          exact (heT₂ Y) ▸ (eT₂ Y).property
        · intro hX
          obtain ⟨Y, hY⟩ := eT₂.surjective ⟨X, hX⟩
          exact ⟨Y, (heT₂ Y).symm.trans (congrArg Subtype.val hY)⟩
      have hcrit₁ := geometricBorel_contraction_criterion_of_positiveRootImage
        B₁ T₁ hB₁ hBclosed₁ hT₁.1 hSplit₁ a₁ hrangeT₁ H₁ hreg₁ hCimage₁.le
      have hcrit₂ (J : a₂) (hregJ : ∀ α : a₂.root, α.1 J ≠ 0)
          (hsignJ : ∀ α : a₂.root, 0 < α.1 J ↔ 0 < α.1 H₂) := by
        have hpos : (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂)
            (show (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) from
              ((yonedaGrp.map B₂.arrow).app (op pt)).hom)).toLinearMap.range ≤
            a₂.toSubmodule ⊔ (⨆ α : {α : a₂.root // 0 < α.1 J},
              (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) := by
          rw [positiveRootSpaceSum_eq_of_root_signs a₂ J H₂ hsignJ]
          exact hCimage₂.le
        exact geometricBorel_contraction_criterion_of_positiveRootImage
          B₂ T₂ hB₂ hBclosed₂ hT₂.1 hSplit₂ a₂ hrangeT₂ J hregJ hpos
      let : Finite M₁ := hfinite₁
      let : Finite M₂ := hfinite₂
      let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
        (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
      let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
        (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
      let CS₁ := fun (δ : Representation ℂ M₁ ℂ) («μ» : Representation ℂ K₁ ℂ) ↦
        distinguishedComplementarySeries (A := Model A₁) (K := K₁)
          (L := Tangent G₁) (U := ℂ)
          (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦
            (normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν).toSubmodule) «μ»
          (fun ν ↦ (normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν)
      let CS₂ := fun (δ : Representation ℂ M₂ ℂ) («μ» : Representation ℂ K₂ ℂ) ↦
        distinguishedComplementarySeries (A := Model A₂) (K := K₂)
          (L := Tangent G₂) (U := ℂ)
          (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦
            (normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν).toSubmodule) «μ»
          (fun ν ↦ (normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν).toRepresentation)
          (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν)
      have htrivδ₁ : (Representation.trivial ℂ K₁ ℂ).comp
          (Subgroup.inclusion ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) =
            Representation.trivial ℂ M₁ ℂ := by
        ext x z
        rfl
      have htrivδ₂ : (Representation.trivial ℂ K₂ ℂ).comp
          (Subgroup.inclusion ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) =
            Representation.trivial ℂ M₂ ℂ := by
        ext x z
        rfl
      have htriv₁ (ν : Model A₁ →ₗ[ℝ] ℂ) :
          HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G₁)
            (EK := Fin nK₁ → ℝ) Q₁ K₁ M₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ)
              (Representation.trivial ℂ K₁ ℂ) roots₁ ν := by
        have h := hrestriction₁ (Representation.trivial ℂ K₁ ℂ) (fun _ ↦ rfl) roots₁ ν
        simpa only [htrivδ₁] using h
      have htriv₂ (ν : Model A₂ →ₗ[ℝ] ℂ) :
          HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G₂)
            (EK := Fin nK₂ → ℝ) Q₂ K₂ M₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ)
              (Representation.trivial ℂ K₂ ℂ) roots₂ ν := by
        have h := hrestriction₂ (Representation.trivial ℂ K₂ ℂ) (fun _ ↦ rfl) roots₂ ν
        simpa only [htrivδ₂] using h
      have hpositiveComparison
          (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap₀ : a₁.map e₀.toLieHom = a₂)
          (hsign₀ : ∀ α : a₂.root,
            0 < α.1 ((e₀.ofSubalgebras a₁ a₂ hmap₀) H₁) ↔ 0 < α.1 H₂) :
          let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
          CS₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ) =
            (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
              CS₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ) := by
        as_zeta_aux_lemma =>
          obtain ⟨Y, e, hY, he, hθe, hprescribed, hmap, hsign, hregTarget,
              r₁, r₂, hr₁, hr₂, A, hcov₁, hcov₂, hsurj₁, hsurj₂,
              hPfin₁, hPfin₂, hz₁, hz₂, hPcov₁, hPcov₂, hPloc₁, hPloc₂,
              hproper₁, hproper₂, hrange₁, hrange₂, hd₁, hd₂, hrel,
              hcompact, hborel, hcartan⟩ :=
            exists_original_finite_common_cover_preserving_cartan
              (EG₁ := Model G₁) (EG₂ := Model G₂)
              (EK₁ := Fin nK₁ → ℝ) (EK₂ := Fin nK₂ → ℝ)
              (G₁ := pt ⟶ G₁.X) (G₂ := pt ⟶ G₂.X) θ₁ θ₂ hs₁ hi₁ hs₂ hi₂
              hinv₁ hinv₂ hK₁ hK₂ R₁ R₂ hR₁ hR₂ hRi₁ hRi₂ hRθ₁ hRθ₂
              a₁ a₂ ha₁ ha₂ hab₁ hab₂ H₁ H₂ hreg₁ hreg₂ Q₁ M₁ Q₂ M₂
              m₁ m₂ b₁ k₁ b₂ k₂ hbs₁.continuous hbs₂.continuous
              (fun g ↦ (hbk₁ g).1) (fun g ↦ (hbk₂ g).1)
              (fun g ↦ (hbk₁ g).2.1) (fun g ↦ (hbk₂ g).2.1)
              (fun x ↦ (honK₁ x).1) (fun x ↦ (honK₂ x).1) hcrit₁ hcrit₂ e₀ hmap₀ hsign₀
          let G₁₀ := Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)
          let G₂₀ := Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)
          let : LocallyConnectedSpace (pt ⟶ G₁.X) :=
            ChartedSpace.locallyConnectedSpace (Model G₁) _
          let : LocallyConnectedSpace (pt ⟶ G₂.X) :=
            ChartedSpace.locallyConnectedSpace (Model G₂) _
          let : Fact (IsOpen (G₁₀ : Set (pt ⟶ G₁.X))) := ⟨isOpen_connectedComponent⟩
          let : Fact (IsOpen (G₂₀ : Set (pt ⟶ G₂.X))) := ⟨isOpen_connectedComponent⟩
          let e₁₀ := r₁.trans (e.trans r₂.symm)
          let EA := LieGroups.lieSubalgebraModelSubmodule
            (LieGroups.lieHomomorphismGraph e₁₀.toLieHom)
          let IA := 𝓘(ℝ, EA)
          let P₁ := G₁₀.subtype.comp A.sourceHom
          let P₂ := G₂₀.subtype.comp A.targetHom
          let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup IA ∞
          let : CompleteSpace EA := FiniteDimensional.complete ℝ EA
          let : Finite P₁.ker := hPfin₁
          let : Finite M₁ := hfinite₁
          let : Finite M₂ := hfinite₂
          have hMB₁ : M₁ ≤ Q₁ := (compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_left
          have hMB₂ : M₂ ≤ Q₂ := (compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_left
          let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
          let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
            (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
          let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
            (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
          have hroots : roots₂ = roots₁.image (fun α ↦ α.comp F.toLinearMap) :=
            positive_root_finset_eq_image_of_original_cartan_equivalence
              e₀ a₁ a₂ hmap₀ c₁ c₂ H₁ H₂ hsign₀
          have hrestriction : e.ofSubalgebras a₁ a₂ hmap = e₀.ofSubalgebras a₁ a₂ hmap₀ := by
            apply LieEquiv.ext
            intro X
            apply Subtype.ext
            exact hprescribed X
          have hlogs := original_commonBorel_logarithms_eq_of_finite_cover
            P₁ P₂ hPcov₁ hPloc₁ hPloc₂.contMDiff Q₁ Q₂ hBi₁ hBi₂ hborel
              M₁ hMB₁ m₁ hm₁ hret₁ R₁ hR₁ hRi₁ e hrel a₁ a₂ hmap H₁ hQimage₁
              c₁ c₂ log₁ log₂ hlog₁ hlog₂ hlogCartan₁ hlogCartan₂
          have hFlog :
              c₂.symm.trans ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁) = F :=
            congrArg (fun f : a₁ ≃ₗ⁅ℝ⁆ a₂ ↦
              c₂.symm.trans (f.symm.toLinearEquiv.trans c₁)) hrestriction
          have htrivδ₁ : (Representation.trivial ℂ K₁ ℂ).comp
              (Subgroup.inclusion ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) =
                Representation.trivial ℂ M₁ ℂ := by
            ext x z
            rfl
          have htrivδ₂ : (Representation.trivial ℂ K₂ ℂ).comp
              (Subgroup.inclusion ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) =
                Representation.trivial ℂ M₂ ℂ := by
            ext x z
            rfl
          have htriv₁ (ν : Model A₁ →ₗ[ℝ] ℂ) :
              HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G₁)
                (EK := Fin nK₁ → ℝ) Q₁ K₁ M₁ m₁ log₁ (Representation.trivial ℂ M₁ ℂ)
                  (Representation.trivial ℂ K₁ ℂ) roots₁ ν := by
            have h := hrestriction₁ (Representation.trivial ℂ K₁ ℂ) (fun _ ↦ rfl) roots₁ ν
            simpa only [htrivδ₁] using h
          have htriv₂ (ν : Model A₂ →ₗ[ℝ] ℂ) :
              HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G₂)
                (EK := Fin nK₂ → ℝ) Q₂ K₂ M₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ)
                  (Representation.trivial ℂ K₂ ℂ) roots₂ ν := by
            have h := hrestriction₂ (Representation.trivial ℂ K₂ ℂ) (fun _ ↦ rfl) roots₂ ν
            simpa only [htrivδ₂] using h
          have hlocSource : IsLocalDiffeomorph IA (Chart G₁) ∞ A.sourceHom :=
            A.isLocalDiffeomorph_sourceHom
          have hdiffTarget : Function.Bijective
              (LieGroups.homLieDifferential (I := IA) (J := Chart G₂) A.targetHom) := by
            have hfun : LieGroups.homLieDifferential (I := IA) (J := Chart G₂) A.targetHom =
                fun X ↦ e₁₀ (LieGroups.homLieDifferential (I := IA) (J := Chart G₁) A.sourceHom X) := by
              funext X
              exact A.differential_relation X
            rw [hfun]
            exact e₁₀.bijective.comp A.sourceDifferential_bijective
          have hlocTarget : IsLocalDiffeomorph IA (Chart G₂) ∞ A.targetHom :=
            LieGroups.isLocalDiffeomorph_hom_of_bijective_differential
              A.targetHom A.contMDiff_targetHom hdiffTarget
          refine full_sphericalComplementarySeries_eq_of_common_cover_logarithms
            (EG₁ := Model G₁) (EG₂ := Model G₂)
            (EK₁ := Fin nK₁ → ℝ) (EK₂ := Fin nK₂ → ℝ)
            (EE := EA) (E := A.Carrier) (G₁ := pt ⟶ G₁.X) (G₂ := pt ⟶ G₂.X)
            (V₁ := Model A₁) (V₂ := Model A₂)
            Q₁ K₁ M₁ Q₂ K₂ M₂ hMB₁ hMB₂ m₁ m₂ hm₁ hm₂ hret₁ hret₂ hmcomp₁ hmcomp₂
              log₁ log₂ a₁ a₂ c₁ c₂ positive₁ positive₂ hpositive₁ hpositive₂ hexp₁ hexp₂
              roots₁ roots₂ htriv₁ htriv₂ F hroots A.sourceHom A.targetHom
              hcov₁ hcov₂ hsurj₁ hsurj₂ hlocSource hlocTarget ?_ ?_ ?_
          · exact hborel
          · exact hcompact
          · intro b
            exact ((hlogs b).trans
              (congrArg (fun f : Model A₂ ≃ₗ[ℝ] Model A₁ ↦ f
                (log₂ (P₂.subgroupComap Q₂ ((MulEquiv.subgroupCongr hborel) b))).toAdd)
                hFlog)).symm
      refine ⟨a₁, hCartan₁, a₂, hCartan₂, H₁, H₂, c₁, c₂, m₁, m₂, log₁, log₂,
        s₁, p₁, s₂, p₂, hreg₁, hreg₂, hCimage₁, hCimage₂, hsB₁, hsp₁, hsB₂, hsp₂,
        hfactor₁, hfactor₂, hc₁, hc₂, ?_⟩
      intro e₀ hmap₀
      let f₀ := e₀.ofSubalgebras a₁ a₂ hmap₀
      let J : a₂ := f₀ H₁
      have hRootEquivData := exists_original_rootEquiv_of_cartan_map e₀ a₁ a₂ hmap₀
      obtain ⟨q, hq, _⟩ := hRootEquivData
      have hregJ (β : a₂.root) : β.1 J ≠ 0 := by
        have hRootPreimage := q.surjective β
        obtain ⟨α, rfl⟩ := hRootPreimage
        change (q α).1 (f₀ H₁) ≠ 0
        rw [hq]
        exact hreg₁ α
      have hQuarterWordData : ∃ Δ : Finset a₂.root,
          (∀ α : a₂.root, α ∈ Δ ↔ IsAddIndecomposable
            (fun β : a₂.root ↦ (β.1 : a₂ →ₗ[ℝ] ℝ)) {β : a₂.root | 0 < β.1 H₂} α) ∧
          ∃ (word : List {α : a₂.root // α ∈ Δ}) (u : cartanFixedSubgroup θ₂),
            u = word.foldr (fun α v ↦ rot₂ α.1 (Real.pi / 2) * v) 1 ∧
            u ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
            ∃ humap : a₂.map
                (LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).toLieHom = a₂,
              (∀ X : a₂,
                ((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
                  a₂ a₂ humap) X =
                  word.foldr (fun α Y ↦ Y - α.1.1 Y •
                    (⟨φ₂ α.1 sl2H, (hφ₂ α.1).2.2.1⟩ : a₂)) X) ∧
              ∀ β : a₂.root, 0 < β.1 H₂ → 0 < β.1
                (((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
                  a₂ a₂ humap) J) :=
        exists_original_simple_quarter_rotation_positive_word
          (EG := Model G₂) (EK := Fin nK₂ → ℝ) (G := pt ⟶ G₂.X) (n := nR₂)
          θ₂ hs₂ hi₂ R₂ hR₂ hRi₂ hRθ₂ a₂ ha₂ hab₂ φ₂ rot₂ hφ₂ hrot₂ f₂ hf₂ hdf₂
          H₂ hreg₂ J hregJ
      obtain ⟨Δ, hSimpleAndWord⟩ := hQuarterWordData
      have hΔ : ∀ α : a₂.root, α ∈ Δ ↔ IsAddIndecomposable
          (fun β : a₂.root ↦ (β.1 : a₂ →ₗ[ℝ] ℝ)) {β : a₂.root | 0 < β.1 H₂} α :=
        hSimpleAndWord.1
      have hWordData : ∃ (word : List {α : a₂.root // α ∈ Δ})
          (u : cartanFixedSubgroup θ₂),
          u = word.foldr (fun α v ↦ rot₂ α.1 (Real.pi / 2) * v) 1 ∧
          u ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
          ∃ humap : a₂.map
              (LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).toLieHom = a₂,
            (∀ X : a₂,
              ((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
                a₂ a₂ humap) X =
                word.foldr (fun α Y ↦ Y - α.1.1 Y •
                  (⟨φ₂ α.1 sl2H, (hφ₂ α.1).2.2.1⟩ : a₂)) X) ∧
            ∀ β : a₂.root, 0 < β.1 H₂ → 0 < β.1
              (((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
                a₂ a₂ humap) J) := hSimpleAndWord.2
      obtain ⟨word, u, hWordAndAction⟩ := hWordData
      have huword : u = word.foldr (fun α v ↦ rot₂ α.1 (Real.pi / 2) * v) 1 :=
        hWordAndAction.1
      have hu₀ : u ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) :=
        hWordAndAction.2.1
      have hActionData : ∃ humap : a₂.map
          (LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).toLieHom = a₂,
          (∀ X : a₂,
            ((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
              a₂ a₂ humap) X =
              word.foldr (fun α Y ↦ Y - α.1.1 Y •
                (⟨φ₂ α.1 sl2H, (hφ₂ α.1).2.2.1⟩ : a₂)) X) ∧
          ∀ β : a₂.root, 0 < β.1 H₂ → 0 < β.1
            (((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
              a₂ a₂ humap) J) := hWordAndAction.2.2
      obtain ⟨humap, hFormulaAndPositivity⟩ := hActionData
      have huformula : ∀ X : a₂,
          ((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
            a₂ a₂ humap) X =
            word.foldr (fun α Y ↦ Y - α.1.1 Y •
              (⟨φ₂ α.1 sl2H, (hφ₂ α.1).2.2.1⟩ : a₂)) X := hFormulaAndPositivity.1
      have hupositivity : ∀ β : a₂.root, 0 < β.1 H₂ → 0 < β.1
          (((LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)).ofSubalgebras
            a₂ a₂ humap) J) := hFormulaAndPositivity.2
      let AdU := LieGroups.lieAdjointEquiv (I := Chart G₂) (u : pt ⟶ G₂.X)
      let w := (AdU.ofSubalgebras a₂ a₂ humap).toLinearEquiv
      let «e₊» := e₀.trans AdU
      have «hmap₊» : a₁.map «e₊».toLieHom = a₂ := by
        calc
          a₁.map «e₊».toLieHom = (a₁.map e₀.toLieHom).map AdU.toLieHom := by
            ext X
            simp only [LieSubalgebra.mem_map]
            constructor
            · rintro ⟨Y, hY, rfl⟩
              exact ⟨e₀ Y, ⟨Y, hY, rfl⟩, rfl⟩
            · rintro ⟨Z, ⟨Y, hY, rfl⟩, rfl⟩
              exact ⟨Y, hY, rfl⟩
          _ = a₂ := by rw [hmap₀, humap]
      have hplusLinear : («e₊».ofSubalgebras a₁ a₂ «hmap₊»).toLinearEquiv =
          f₀.toLinearEquiv.trans w := by
        ext X
        rfl
      have hsignW := (root_signs_eq_of_positive_imp_of_cartan_negation
        a₂ (mulAutDifferential θ₂ hs₂ hi₂) ha₂ H₂ (w J) hreg₂ hupositivity).1
      have «hsign₊» (β : a₂.root) :
          0 < β.1 ((«e₊».ofSubalgebras a₁ a₂ «hmap₊») H₁) ↔ 0 < β.1 H₂ := by
        change 0 < β.1 ((«e₊».ofSubalgebras a₁ a₂ «hmap₊»).toLinearEquiv H₁) ↔ _
        rw [hplusLinear]
        exact hsignW β
      have hcorrected := hpositiveComparison «e₊» «hmap₊» «hsign₊»
      dsimp only at hcorrected
      have hFplus :
          c₂.symm.trans ((«e₊».ofSubalgebras a₁ a₂ «hmap₊»).symm.toLinearEquiv.trans c₁) =
            c₂.symm.trans ((f₀.toLinearEquiv.trans w).symm.trans c₁) := by
        change c₂.symm.trans
          ((«e₊».ofSubalgebras a₁ a₂ «hmap₊»).toLinearEquiv.symm.trans c₁) = _
        rw [hplusLinear]
      rw [hFplus] at hcorrected
      let spherical₂ : Set (Model A₂ →ₗ[ℝ] ℂ) :=
        CS₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ)
      have hsimpleInvariant (ν : Model A₂ →ₗ[ℝ] ℂ)
          (i : {α : a₂.root // α ∈ Δ}) :
          ν ∈ spherical₂ ↔
            (ν - ν (c₂ (⟨φ₂ i.1 sl2H, (hφ₂ i.1).2.2.1⟩ : a₂)) •
              (Algebra.linearMap ℝ ℂ).comp
                ((i.1.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)) ∈ spherical₂ := by
        let P₂ := fun ξ : Model A₂ →ₗ[ℝ] ℂ ↦
          normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ ξ
        let d₂ := fun ξ : Model A₂ →ₗ[ℝ] ℂ ↦
          normalizedPrincipalSeriesLieAction (Chart G₂) Q₂ K₂ m₂ log₂
            (Representation.trivial ℂ M₂ ℂ) roots₂ ξ
        have hmem (ξ : Model A₂ →ₗ[ℝ] ℂ) :
            ξ ∈ spherical₂ ↔
              IsUnitarizableDistinguishedConstituent (K := K₂) (V := (P₂ ξ).toSubmodule)
                (L := Tangent G₂) (U := ℂ) (P₂ ξ).toRepresentation (d₂ ξ)
                (Representation.trivial ℂ K₂ ℂ) :=
          mem_complementarySeries_iff (A := Model A₂) (K := K₂) (L := Tangent G₂)
            (U := ℂ) (W := fun ξ ↦ (P₂ ξ).toSubmodule)
            (Representation.trivial ℂ K₂ ℂ) (fun ξ ↦ (P₂ ξ).toRepresentation) d₂ ξ
        have h := hreflection₂ i.1 (hφ₂ i.1).2.2.1 ((hΔ i.1).mp i.property) ν
        exact (hmem ν).trans (h.trans (hmem _).symm)
      have hwordInvariant := parameter_predicate_invariant_original_coroot_word
        («ι» := {α : a₂.root // α ∈ Δ}) (V := a₂) (A := Model A₂) c₂
        (fun α : {α : a₂.root // α ∈ Δ} ↦ (α.1.1 : a₂ →ₗ[ℝ] ℝ))
        (fun α ↦ (⟨φ₂ α.1 sl2H, (hφ₂ α.1).2.2.1⟩ : a₂))
        (fun ν ↦ ν ∈ spherical₂) hsimpleInvariant word w huformula
      have hCS := prescribed_cartan_parameter_preimage_eq_of_target_invariance
        c₁ c₂ f₀.toLinearEquiv w
        (CS₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ))
        (CS₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ))
        hwordInvariant.2 hcorrected
      refine ⟨hCS, ?_⟩
      intro δ₁ δ₂ hδ₁ hδ₂
      choose μ₁ hμδ₁ hμ₁ hrest₁ using hext₁ δ₁ hδ₁
      choose μ₂ hμδ₂ hμ₂ hrest₂ using hext₂ δ₂ hδ₂
      as_zeta_aux_lemma =>
        refine ⟨μ₁, μ₂, hμδ₁, hμδ₂, hμ₁, hμ₂, ?_⟩
        have hs₁ := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
          (EG := Model G₁) (EK := Fin nK₁ → ℝ) (G := pt ⟶ G₁.X) (A := Model A₁)
          Q₁ K₁ M₁ m₁ log₁ δ₁ μ₁ roots₁ hmcomp₁ hμ₁ (hrest₁ roots₁) htriv₁
        have hs₂ := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
          (EG := Model G₂) (EK := Fin nK₂ → ℝ) (G := pt ⟶ G₂.X) (A := Model A₂)
          Q₂ K₂ M₂ m₂ log₂ δ₂ μ₂ roots₂ hmcomp₂ hμ₂ (hrest₂ roots₂) htriv₂
        rw [hs₁, hs₂]
        exact hCS


set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 8000000 in
/-- The same original geometric families work for every prescribed
Cartan equivalence. Their literal complementary-series parameter map
is the originally prescribed inverse Cartan restriction. No compatibility
with either chosen positive system is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria, unitary_shimura.linear_pseudospherical_types
-/
theorem exists_original_geometric_complementarySeries_prescribed_cartan_maps
    (G₁ G₂ : Grp (Over S))
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (T₁ B₁ : Subobject G₁) (T₂ B₂ : Subobject G₂)
    (hT₁ : IsGeometricMaximalTorus ℝ ℂ G₁ T₁)
    (hT₂ : IsGeometricMaximalTorus ℝ ℂ G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S)))
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hTB₁ : T₁ ≤ B₁) (hTB₂ : T₂ ≤ B₂)
    (ϑ₁ : G₁ ⟶ G₁) (ϑ₂ : G₂ ⟶ G₂)
    (hϑ₁ : ϑ₁ ≫ ϑ₁ = 𝟙 G₁) (hϑ₂ : ϑ₂ ≫ ϑ₂ = 𝟙 G₂)
    (θ₁ : MulAut (pt ⟶ G₁.X)) (θ₂ : MulAut (pt ⟶ G₂.X))
    (hreal₁ : ∀ x, θ₁ x = x ≫ ϑ₁.hom.hom)
    (hreal₂ : ∀ x, θ₂ x = x ≫ ϑ₂.hom.hom)
    (hc₁ : @IsCompact (points ℝ G₁.X.left ℂ) (complexPointsTopology G₁.X.left)
      {z | z ≫ ϑ₁.hom.hom = points.map ℝ G₁.X.left Complex.conjAe.toAlgHom z})
    (hc₂ : @IsCompact (points ℝ G₂.X.left ℂ) (complexPointsTopology G₂.X.left)
      {z | z ≫ ϑ₂.hom.hom = points.map ℝ G₂.X.left Complex.conjAe.toAlgHom z})
    (hA₁ : borelThetaIntersection θ₁ (subgroupSchemePoints G₁ B₁ pt) =
      subgroupSchemePoints G₁ T₁ pt)
    (hA₂ : borelThetaIntersection θ₂ (subgroupSchemePoints G₂ B₂ pt) =
      subgroupSchemePoints G₂ T₂ pt) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁.1
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂.1
    let : IsClosedImmersion B₁.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₁ B₁ hB₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G₂ B₂ hB₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    let : Smooth C₁.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₁ B₁ hB₁).1
    let : Smooth C₂.X.hom := (smooth_geometricallyConnected_of_geometricBorel G₂ B₂ hB₂).1
    let Q₁ := subgroupSchemePoints G₁ B₁ pt
    let Q₂ := subgroupSchemePoints G₂ B₂ pt
    let K₁ := cartanFixedSubgroup θ₁
    letI monoidK₁ : Monoid K₁ := (Subgroup.toGroup K₁).toMonoid
    let K₂ := cartanFixedSubgroup θ₂
    letI monoidK₂ : Monoid K₂ := (Subgroup.toGroup K₂).toMonoid
    let M₁ := compactCartanIntersection θ₁ Q₁
    let M₂ := compactCartanIntersection θ₂ Q₂
    let i₁ : (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map B₁.arrow).app (op pt)).hom
    let i₂ : (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map B₂.arrow).app (op pt)).hom
    let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) :=
      ((yonedaGrp.map T₁.arrow).app (op pt)).hom
    let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) :=
      ((yonedaGrp.map T₂.arrow).app (op pt)).hom
    let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
    let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
    ∃ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (hCartan₁ : a₁.IsCartanSubalgebra)
      (a₂ : LieSubalgebra ℝ (Tangent G₂)) (hCartan₂ : a₂.IsCartanSubalgebra),
      let := hCartan₁
      let := hCartan₂
      ∃ (H₁ : a₁) (H₂ : a₂) (c₁ : a₁ ≃ₗ[ℝ] Model A₁) (c₂ : a₂ ≃ₗ[ℝ] Model A₂)
        (m₁ : Q₁ →* M₁) (m₂ : Q₂ →* M₂)
        (log₁ : Q₁ →* Multiplicative (Model A₁))
        (log₂ : Q₂ →* Multiplicative (Model A₂))
        (s₁ : A₁ ⟶ C₁) (p₁ : C₁ ⟶ A₁) (s₂ : A₂ ⟶ C₂) (p₂ : C₂ ⟶ A₂),
        (∀ α : a₁.root, α.1 H₁ ≠ 0) ∧ (∀ α : a₂.root, α.1 H₂ ≠ 0) ∧
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).toLinearMap.range = a₁.toSubmodule ⊔
            (⨆ α : {α : a₁.root // 0 < α.1 H₁},
              (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).toLinearMap.range = a₂.toSubmodule ⊔
            (⨆ α : {α : a₂.root // 0 < α.1 H₂},
              (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) ∧
        s₁ ≫ B₁.arrow = T₁.arrow ∧ s₁ ≫ p₁ = 𝟙 A₁ ∧
        s₂ ≫ B₂.arrow = T₂.arrow ∧ s₂ ≫ p₂ = 𝟙 A₂ ∧
        (∀ x : pt ⟶ C₁.X, (m₁ (i₁.rangeRestrict x) : pt ⟶ G₁.X) *
          j₁ (lieGroupExp (I := Chart A₁) (cT₁.symm (log₁ (i₁.rangeRestrict x)).toAdd)) =
            j₁ (x ≫ p₁.hom.hom)) ∧
        (∀ x : pt ⟶ C₂.X, (m₂ (i₂.rangeRestrict x) : pt ⟶ G₂.X) *
          j₂ (lieGroupExp (I := Chart A₂) (cT₂.symm (log₂ (i₂.rangeRestrict x)).toAdd)) =
            j₂ (x ≫ p₂.hom.hom)) ∧
        (∀ X : Tangent A₁, (c₁.symm (cT₁ X) : Tangent G₁) =
          LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁ X) ∧
        (∀ X : Tangent A₂, (c₂.symm (cT₂ X) : Tangent G₂) =
          LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂ X) ∧
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap₀ : a₁.map e₀.toLieHom = a₂),
            let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
            let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
              (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
            let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
              (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
            let P := fun (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν
            let Q := fun (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν
            let : ∀ (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ),
                AddCommGroup (P δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₁.subtype
                  (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                (P δ ν).toSubmodule
            let : ∀ (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ),
                AddCommGroup (Q δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ)
                (M := Representation.coindV Q₂.subtype
                  (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                (Q δ ν).toSubmodule
            let C₁ := fun (δ : Representation ℂ M₁ ℂ) («μ» : Representation ℂ K₁ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₁) (L := Tangent G₁)
                (W := fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ (P δ ν).toSubmodule)
                «μ» (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₁)
                    (W := Representation.coindV Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν))
                    (ρ := (Representation.coind Q₁.subtype
                      (normalizedInducingRepresentation m₁ log₁ δ roots₁ ν)).comp K₁.subtype)
                    (P δ ν))
                (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₁)
                  Q₁ K₁ m₁ log₁ δ roots₁ ν)
            let C₂ := fun (δ : Representation ℂ M₂ ℂ) («μ» : Representation ℂ K₂ ℂ) ↦
              distinguishedComplementarySeries (A := Model A₂) (L := Tangent G₂)
                (W := fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ (Q δ ν).toSubmodule)
                «μ» (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦
                  Subrepresentation.toRepresentation (A := ℂ) (G := K₂)
                    (W := Representation.coindV Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν))
                    (ρ := (Representation.coind Q₂.subtype
                      (normalizedInducingRepresentation m₂ log₂ δ roots₂ ν)).comp K₂.subtype)
                    (Q δ ν))
                (fun ν : Model A₂ →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction (Chart G₂)
                  Q₂ K₂ m₂ log₂ δ roots₂ ν)
            C₁ (Representation.trivial ℂ M₁ ℂ) (Representation.trivial ℂ K₁ ℂ) =
              (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                C₂ (Representation.trivial ℂ M₂ ℂ) (Representation.trivial ℂ K₂ ℂ) ∧
            ∀ (δ₁ : Representation ℂ M₁ ℂ) (δ₂ : Representation ℂ M₂ ℂ),
              (∀ x : M₁, (x : pt ⟶ G₁.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₁.X) → δ₁ x = 1) →
              (∀ x : M₂, (x : pt ⟶ G₂.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G₂.X) → δ₂ x = 1) →
              ∃ (μ₁ : Representation ℂ K₁ ℂ) (μ₂ : Representation ℂ K₂ ℂ),
                μ₁.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₁ Q₁).le.trans inf_le_right)) = δ₁ ∧
                μ₂.comp (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ₂ Q₂).le.trans inf_le_right)) = δ₂ ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)).comap K₁.subtype,
                  μ₁ (x : K₁) = 1) ∧
                (∀ x : (Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)).comap K₂.subtype,
                  μ₂ (x : K₂) = 1) ∧
                C₁ δ₁ μ₁ = (fun ν : Model A₁ →ₗ[ℝ] ℂ ↦ ν.comp F.toLinearMap) ⁻¹'
                  C₂ δ₂ μ₂ := by
  exact originalGeometricCartanComparisonProof G₁ G₂ T₁ B₁ T₂ B₂ hT₁ hT₂ hSplit₁ hSplit₂ hB₁ hB₂ hTB₁ hTB₂ ϑ₁ ϑ₂ hϑ₁ hϑ₂ θ₁ θ₂ hreal₁ hreal₂ hc₁ hc₂ hA₁ hA₂

end Langlands.RealCoveringGroups
