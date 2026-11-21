import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricPrescribedComplementarySeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelRootSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverFullSphericalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCommonBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries

/-!
# The prescribed comparison from the original inclusion differentials

Only the original torus and Borel inclusion differential images occur in
the prescribed compatibility hypotheses. Their original coordinate and
root-image formulas derive the Cartan map and all positive-root signs.
The same original inducing witnesses then give the exact prescribed
complementary-series parameter map.

`Multiplicative V` denotes the additive original Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Compatibility of the actual original torus and Borel inclusion
images gives the original geometric complementary-series comparison
under the prescribed local Cartan map itself.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_complementarySeries_prescribed_borel_maps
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
    let K₂ := cartanFixedSubgroup θ₂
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
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).
          toLinearMap.range = a₁.toSubmodule ⊔
            (⨆ α : {α : a₁.root // 0 < α.1 H₁},
              (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).
          toLinearMap.range = a₂.toSubmodule ⊔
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
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂),
          (LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁) j₁).
            toLinearMap.range.map e₀.toLinearEquiv.toLinearMap =
              (LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂) j₂).
                toLinearMap.range →
          (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁) i₁).
            toLinearMap.range.map e₀.toLinearEquiv.toLinearMap =
              (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂) i₂).
                toLinearMap.range →
          ∃ hmap₀ : a₁.map e₀.toLieHom = a₂,
          ∃ (Y : derivedSeries ℝ (Tangent G₂) 1) (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂),
            lieGroupExp (I := Chart G₂) (Y : Tangent G₂) ∈
              Subgroup.connectedComponentOfOne (pt ⟶ G₂.X) ∧
            (∀ X, e X = (LieGroups.lieAdjointEquiv (I := Chart G₂)
              (lieGroupExp (I := Chart G₂) (Y : Tangent G₂))).symm (e₀ X)) ∧
            (∀ X, e (mfderiv (Chart G₁) (Chart G₁) θ₁ 1 X) =
              mfderiv (Chart G₂) (Chart G₂) θ₂ 1 (e X)) ∧
            (∀ X : a₁, e (X : Tangent G₁) = e₀ (X : Tangent G₁)) ∧
            let F := c₂.symm.trans ((e₀.ofSubalgebras a₁ a₂ hmap₀).symm.toLinearEquiv.trans c₁)
            let roots₁ := (Finset.univ.filter (fun α : a₁.root ↦ 0 < α.1 H₁)).image
              (fun α ↦ (α.1 : a₁ →ₗ[ℝ] ℝ).comp c₁.symm.toLinearMap)
            let roots₂ := (Finset.univ.filter (fun α : a₂.root ↦ 0 < α.1 H₂)).image
              (fun α ↦ (α.1 : a₂ →ₗ[ℝ] ℝ).comp c₂.symm.toLinearMap)
            let P := fun (δ : Representation ℂ M₁ ℂ) (ν : Model A₁ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₁) Q₁ K₁ m₁ log₁ δ roots₁ ν
            let Q := fun (δ : Representation ℂ M₂ ℂ) (ν : Model A₂ →ₗ[ℝ] ℂ) ↦
              normalizedPrincipalSeries (Chart G₂) Q₂ K₂ m₂ log₂ δ roots₂ ν
            let : ∀ δ ν, AddCommGroup (P δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ) (P δ ν).toSubmodule
            let : ∀ δ ν, AddCommGroup (Q δ ν).toSubmodule :=
              fun δ ν ↦ Submodule.addCommGroup (R := ℂ) (Q δ ν).toSubmodule
            let C₁ := fun (δ : Representation ℂ M₁ ℂ) (μ : Representation ℂ K₁ ℂ) ↦
              distinguishedComplementarySeries μ (fun ν ↦ (P δ ν).toRepresentation)
                (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₁)
                  Q₁ K₁ m₁ log₁ δ roots₁ ν)
            let C₂ := fun (δ : Representation ℂ M₂ ℂ) (μ : Representation ℂ K₂ ℂ) ↦
              distinguishedComplementarySeries μ (fun ν ↦ (Q δ ν).toRepresentation)
                (fun ν ↦ normalizedPrincipalSeriesLieAction (Chart G₂)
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
  classical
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
  let j₁ : (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) := ((yonedaGrp.map T₁.arrow).app (op pt)).hom
  let j₂ : (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) := ((yonedaGrp.map T₂.arrow).app (op pt)).hom
  let cT₁ := LieGroups.lieAlgebraModelEquiv (I := Chart A₁) (G := pt ⟶ A₁.X)
  let cT₂ := LieGroups.lieAlgebraModelEquiv (I := Chart A₂) (G := pt ⟶ A₂.X)
  dsimp only
  obtain ⟨a₁, hCartan₁, a₂, hCartan₂, H₁, H₂, c₁, c₂, m₁, m₂, log₁, log₂,
      s₁, p₁, s₂, p₂, hreg₁, hreg₂, hBimage₁, hBimage₂,
      hsB₁, hsp₁, hsB₂, hsp₂, hfactor₁, hfactor₂, hc₁, hc₂, hcomparison⟩ :=
    exists_original_geometric_complementarySeries_prescribed_positive_maps
      G₁ G₂ T₁ B₁ T₂ B₂ hT₁ hT₂ hSplit₁ hSplit₂ hB₁ hB₂ hTB₁ hTB₂
      ϑ₁ ϑ₂ hϑ₁ hϑ₂ θ₁ θ₂ hreal₁ hreal₂ hc₁ hc₂ hA₁ hA₂
  let := hCartan₁
  let := hCartan₂
  have hTimage₁ : (LieGroups.homLieDifferential
      (I := Chart A₁) (J := Chart G₁) j₁).toLinearMap.range = a₁.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      rw [← hc₁ Y]
      exact (c₁.symm (cT₁ Y)).property
    · intro hX
      let Y := cT₁.symm (c₁ ⟨X, hX⟩)
      refine ⟨Y, ?_⟩
      rw [← hc₁ Y]
      simp only [Y, cT₁.apply_symm_apply, c₁.symm_apply_apply]
  have hTimage₂ : (LieGroups.homLieDifferential
      (I := Chart A₂) (J := Chart G₂) j₂).toLinearMap.range = a₂.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      rw [← hc₂ Y]
      exact (c₂.symm (cT₂ Y)).property
    · intro hX
      let Y := cT₂.symm (c₂ ⟨X, hX⟩)
      refine ⟨Y, ?_⟩
      rw [← hc₂ Y]
      simp only [Y, cT₂.apply_symm_apply, c₂.symm_apply_apply]
  refine ⟨a₁, hCartan₁, a₂, hCartan₂, H₁, H₂, c₁, c₂, m₁, m₂, log₁, log₂,
    s₁, p₁, s₂, p₂, hreg₁, hreg₂, hBimage₁, hBimage₂,
    hsB₁, hsp₁, hsB₂, hsp₂, hfactor₁, hfactor₂, hc₁, hc₂, ?_⟩
  intro e₀ hTmap hBmap
  have hmap₀ : a₁.map e₀.toLieHom = a₂ := by
    apply LieSubalgebra.toSubmodule_injective
    change a₁.toSubmodule.map e₀.toLinearEquiv.toLinearMap = a₂.toSubmodule
    rw [← hTimage₁, ← hTimage₂]
    exact hTmap
  have hsign₀ : ∀ α : a₂.root,
      0 < α.1 ((e₀.ofSubalgebras a₁ a₂ hmap₀) H₁) ↔ 0 < α.1 H₂ := by
    apply positive_root_signs_of_mapped_borelLieImage e₀ a₁ a₂ hmap₀ H₁ H₂
    rw [← hBimage₁, ← hBimage₂]
    exact hBmap
  exact ⟨hmap₀, hcomparison e₀ hmap₀ hsign₀⟩

end Langlands.RealCoveringGroups
