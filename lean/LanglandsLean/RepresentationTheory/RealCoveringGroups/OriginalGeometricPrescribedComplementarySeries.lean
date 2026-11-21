import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCompatibleCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCoverFullSphericalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCommonBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ScalarSphericalComplementarySeries

/-!
# The original geometric families under prescribed positive Cartan maps

Choose each original geometric family once, before the prescribed local
Lie equivalence. The actual correcting exponential preserves its exact
Cartan restriction, so the original complementary-series comparison uses
that prescribed dual map itself for every positive-compatible equivalence.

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
set_option maxHeartbeats 18000000 in
/-- The same original geometric inducing maps work for every prescribed
positive-compatible Cartan equivalence. The exact prescribed Cartan
restriction, rather than a further compact correction, determines the
literal complementary-series parameter map.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_complementarySeries_prescribed_positive_maps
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
        ∀ (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) (hmap₀ : a₁.map e₀.toLieHom = a₂),
          (∀ α : a₂.root, 0 < α.1 ((e₀.ofSubalgebras a₁ a₂ hmap₀) H₁) ↔ 0 < α.1 H₂) →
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
  let Q₁ := subgroupSchemePoints G₁ B₁ pt
  let Q₂ := subgroupSchemePoints G₂ B₂ pt
  let K₁ := cartanFixedSubgroup θ₁
  let K₂ := cartanFixedSubgroup θ₂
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
  obtain ⟨nK₁, cK₁, hLK₁, hcompact₁, nB₁, cB₁, hLB₁, hs₁, hi₁, hK₁,
      a₁, hCartan₁, htri₁, eT₁, φ₁, rot₁, f₁,
      heT₁, hinv₁, ha₁, hab₁, hφ₁, hrot₁, hf₁, hdf₁,
      nR₁, R₁, hR₁, hRi₁, hRθ₁, H₁, s₁, p₁, hH₁, hreg₁, hsB₁, hsp₁,
      m₁, log₁, c₁, positive₁, hm₁, hlog₁, hmcomp₁, hret₁,
      hcontract₁, hsim₁, hlocal₁, hfinite₁, hsquare₁, hmeet₁, hfactor₁,
      hBi₁, hQimage₁, hCimage₁, hc₁, hpositive₁, hexp₁, hposcomp₁, hlogCartan₁,
      b₁, k₁, hbs₁, hks₁, hbk₁, honK₁, hrestriction₁, hext₁⟩ :=
    exists_original_geometric_spherical_data G₁ T₁ B₁ hT₁ hSplit₁ hB₁ hTB₁
      ϑ₁ hϑ₁ θ₁ hreal₁ hc₁ hA₁
  let := cK₁
  let := hLK₁
  let := hcompact₁
  let := cB₁
  let := hLB₁
  let := hCartan₁
  let := htri₁
  let : SimplyConnectedSpace m₁.ker := hsim₁
  let : LocallyPathConnectedSpace m₁.ker := hlocal₁
  obtain ⟨nK₂, cK₂, hLK₂, hcompact₂, nB₂, cB₂, hLB₂, hs₂, hi₂, hK₂,
      a₂, hCartan₂, htri₂, eT₂, φ₂, rot₂, f₂,
      heT₂, hinv₂, ha₂, hab₂, hφ₂, hrot₂, hf₂, hdf₂,
      nR₂, R₂, hR₂, hRi₂, hRθ₂, H₂, s₂, p₂, hH₂, hreg₂, hsB₂, hsp₂,
      m₂, log₂, c₂, positive₂, hm₂, hlog₂, hmcomp₂, hret₂,
      hcontract₂, hsim₂, hlocal₂, hfinite₂, hsquare₂, hmeet₂, hfactor₂,
      hBi₂, hQimage₂, hCimage₂, hc₂, hpositive₂, hexp₂, hposcomp₂, hlogCartan₂,
      b₂, k₂, hbs₂, hks₂, hbk₂, honK₂, hrestriction₂, hext₂⟩ :=
    exists_original_geometric_spherical_data G₂ T₂ B₂ hT₂ hSplit₂ hB₂ hTB₂
      ϑ₂ hϑ₂ θ₂ hreal₂ hc₂ hA₂
  let := cK₂
  let := hLK₂
  let := hcompact₂
  let := cB₂
  let := hLB₂
  let := hCartan₂
  let := htri₂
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
  refine ⟨a₁, hCartan₁, a₂, hCartan₂, H₁, H₂, c₁, c₂, m₁, m₂, log₁, log₂,
    s₁, p₁, s₂, p₂, hreg₁, hreg₂, hCimage₁, hCimage₂, hsB₁, hsp₁, hsB₂, hsp₂,
    hfactor₁, hfactor₂, hc₁, hc₂, ?_⟩
  intro e₀ hmap₀ hsign₀
  obtain ⟨Y, e, hY, he, hθe, hprescribed, hmap, hsign, hregTarget,
      r₁, r₂, hr₁, hr₂, A, hcov₁, hcov₂, hsurj₁, hsurj₂,
      hPfin₁, hPfin₂, hz₁, hz₂, hPcov₁, hPcov₂, hPloc₁, hPloc₂,
      hproper₁, hproper₂, hrange₁, hrange₂, hd₁, hd₂, hrel,
      hcompact, hborel, hcartan⟩ :=
    exists_original_finite_common_cover_preserving_cartan θ₁ θ₂ hs₁ hi₁ hs₂ hi₂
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
  rw [hrestriction] at hlogs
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
    rw [htrivδ₁] at h
    exact h
  have htriv₂ (ν : Model A₂ →ₗ[ℝ] ℂ) :
      HasSphericalDistinguishedPrincipalSeriesRestriction (EG := Model G₂)
        (EK := Fin nK₂ → ℝ) Q₂ K₂ M₂ m₂ log₂ (Representation.trivial ℂ M₂ ℂ)
          (Representation.trivial ℂ K₂ ℂ) roots₂ ν := by
    have h := hrestriction₂ (Representation.trivial ℂ K₂ ℂ) (fun _ ↦ rfl) roots₂ ν
    rw [htrivδ₂] at h
    exact h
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
  have hCS := full_sphericalComplementarySeries_eq_of_common_cover_logarithms
    Q₁ K₁ M₁ Q₂ K₂ M₂ hMB₁ hMB₂ m₁ m₂ hm₁ hm₂ hret₁ hret₂ hmcomp₁ hmcomp₂
      log₁ log₂ a₁ a₂ c₁ c₂ positive₁ positive₂ hpositive₁ hpositive₂ hexp₁ hexp₂
      roots₁ roots₂ htriv₁ htriv₂ F hroots A.sourceHom A.targetHom
      hcov₁ hcov₂ hsurj₁ hsurj₂ hlocSource hlocTarget hborel hcompact
      (fun b ↦ (hlogs b).symm)
  refine ⟨Y, e, hY, he, hθe, hprescribed, hCS, ?_⟩
  intro δ₁ δ₂ hδ₁ hδ₂
  obtain ⟨μ₁, hμδ₁, hμ₁, hrest₁⟩ := hext₁ δ₁ hδ₁
  obtain ⟨μ₂, hμδ₂, hμ₂, hrest₂⟩ := hext₂ δ₂ hδ₂
  refine ⟨μ₁, μ₂, hμδ₁, hμδ₂, hμ₁, hμ₂, ?_⟩
  have hs₁ := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    Q₁ K₁ M₁ m₁ log₁ δ₁ μ₁ roots₁ hmcomp₁ hμ₁ (hrest₁ roots₁) htriv₁
  have hs₂ := scalarComplementarySeries_eq_spherical_of_same_inducing_maps
    Q₂ K₂ M₂ m₂ log₂ δ₂ μ₂ roots₂ hmcomp₂ hμ₂ (hrest₂ roots₂) htriv₂
  rw [hs₁, hs₂]
  exact hCS

end Langlands.RealCoveringGroups
