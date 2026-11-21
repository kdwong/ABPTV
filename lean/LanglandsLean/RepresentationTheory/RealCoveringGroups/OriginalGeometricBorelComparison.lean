import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedBorelContraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProperCommonContraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSigns

/-!
# The full original geometric Borel inverse images

The original compatible Cartan map and original root signs give two
original geometric contraction criteria for the same actual common
tangent direction. Properness of the original ambient projections
then identifies the full original Borel inverse images.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

local instance originalGeometricBorelComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Compatible original Cartans and positive systems identify the full
original geometric Borel inverse images under the proper original
common projections. Both contraction criteria are derived from the
same original geometric Borel filtration theorem in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_geometricBorel_preimages_eq_of_compatible_positive_systems
    {G₁ G₂ : Grp (Over S)}
    [IsAffine G₁.X.left] [Smooth G₁.X.hom] [GeometricallyConnected G₁.X.hom]
    [IsAffine G₂.X.left] [Smooth G₂.X.hom] [GeometricallyConnected G₂.X.hom]
    (B₁ T₁ : Subobject G₁) (B₂ T₂ : Subobject G₂)
    (hB₁ : IsGeometricBorelSubgroup ℝ ℂ G₁ B₁)
    (hB₂ : IsGeometricBorelSubgroup ℝ ℂ G₂ B₂)
    (hBclosed₁ : IsClosedSubgroupScheme G₁ B₁)
    (hBclosed₂ : IsClosedSubgroupScheme G₂ B₂)
    [Smooth (B₁ : Grp (Over S)).X.hom]
    [GeometricallyConnected (B₁ : Grp (Over S)).X.hom]
    [Smooth (B₂ : Grp (Over S)).X.hom]
    [GeometricallyConnected (B₂ : Grp (Over S)).X.hom]
    (hT₁ : IsClosedSubgroupScheme G₁ T₁) (hT₂ : IsClosedSubgroupScheme G₂ T₂)
    (hSplit₁ : IsSplitTorus ℝ (T₁ : Grp (Over S)))
    (hSplit₂ : IsSplitTorus ℝ (T₂ : Grp (Over S))) :
    let A₁ := (T₁ : Grp (Over S))
    let A₂ := (T₂ : Grp (Over S))
    let C₁ := (B₁ : Grp (Over S))
    let C₂ := (B₂ : Grp (Over S))
    let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁
    let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂
    let : IsClosedImmersion B₁.arrow.hom.hom.left := hBclosed₁
    let : IsClosedImmersion B₂.arrow.hom.hom.left := hBclosed₂
    let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
    let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
    let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
    let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
    let : Smooth A₁.X.hom := hSplit₁.smooth
    let : Smooth A₂.X.hom := hSplit₂.smooth
    ∀ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (a₂ : LieSubalgebra ℝ (Tangent G₂))
      [a₁.IsCartanSubalgebra] [a₂.IsCartanSubalgebra]
      [IsTriangularizable ℝ a₁ (Tangent G₁)]
      [IsTriangularizable ℝ a₂ (Tangent G₂)],
      (LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁)
        (show (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) from
          ((yonedaGrp.map T₁.arrow).app (op pt)).hom)).toLinearMap.range = a₁.toSubmodule →
      (LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂)
        (show (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) from
          ((yonedaGrp.map T₂.arrow).app (op pt)).hom)).toLinearMap.range = a₂.toSubmodule →
    ∀ (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂)
      (hmap : a₁.map e.toLieHom = a₂) (H₁ : a₁) (H₂ : a₂),
      (∀ α : a₁.root, α.1 H₁ ≠ 0) →
      (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁)
        (show (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) from
          ((yonedaGrp.map B₁.arrow).app (op pt)).hom)).toLinearMap.range ≤
        a₁.toSubmodule ⊔ (⨆ α : {α : a₁.root // 0 < α.1 H₁},
          (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) →
      (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂)
        (show (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) from
          ((yonedaGrp.map B₂.arrow).app (op pt)).hom)).toLinearMap.range ≤
        a₂.toSubmodule ⊔ (⨆ α : {α : a₂.root // 0 < α.1 H₂},
          (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) →
      (∀ β : a₂.root, 0 < β.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ↔ 0 < β.1 H₂) →
    ∀ {EE E : Type*}
      [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
      [Group E] [TopologicalSpace E] [T2Space E]
      [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E],
    ∀ (p₁ : E →* (pt ⟶ G₁.X)) (p₂ : E →* (pt ⟶ G₂.X)),
      IsProperMap (p₁ : E → (pt ⟶ G₁.X)) →
      IsProperMap (p₂ : E → (pt ⟶ G₂.X)) →
      ContMDiff 𝓘(ℝ, EE) (Chart G₁) ∞ p₁ →
      ContMDiff 𝓘(ℝ, EE) (Chart G₂) ∞ p₂ →
      Function.Surjective (LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := Chart G₁) p₁) →
      (∀ X : GroupLieAlgebra 𝓘(ℝ, EE) E,
        e (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := Chart G₁) p₁ X) =
          LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := Chart G₂) p₂ X) →
      (subgroupSchemePoints G₁ B₁ pt).comap p₁ =
        (subgroupSchemePoints G₂ B₂ pt).comap p₂ := by
  dsimp only
  let A₁ := (T₁ : Grp (Over S))
  let A₂ := (T₂ : Grp (Over S))
  let C₁ := (B₁ : Grp (Over S))
  let C₂ := (B₂ : Grp (Over S))
  let : IsClosedImmersion T₁.arrow.hom.hom.left := hT₁
  let : IsClosedImmersion T₂.arrow.hom.hom.left := hT₂
  let : IsClosedImmersion B₁.arrow.hom.hom.left := hBclosed₁
  let : IsClosedImmersion B₂.arrow.hom.hom.left := hBclosed₂
  let : IsAffine A₁.X.left := isAffine_of_isAffineHom T₁.arrow.hom.hom.left
  let : IsAffine A₂.X.left := isAffine_of_isAffineHom T₂.arrow.hom.hom.left
  let : IsAffine C₁.X.left := isAffine_of_isAffineHom B₁.arrow.hom.hom.left
  let : IsAffine C₂.X.left := isAffine_of_isAffineHom B₂.arrow.hom.hom.left
  let : Smooth A₁.X.hom := hSplit₁.smooth
  let : Smooth A₂.X.hom := hSplit₂.smooth
  let : CompleteSpace (Model G₁) := FiniteDimensional.complete ℝ (Model G₁)
  let : CompleteSpace (Model G₂) := FiniteDimensional.complete ℝ (Model G₂)
  intro a₁ a₂ _ _ _ _ ha₁ ha₂ e hmap H₁ H₂ hreg₁ hpos₁ hpos₂ hsign
    EE E _ _ _ _ _ _ _ _ p₁ p₂ hproper₁ hproper₂ hsm₁ hsm₂ hsurj hrel
  let f := e.ofSubalgebras a₁ a₂ hmap
  obtain ⟨q, hq, _⟩ := exists_original_rootEquiv_of_cartan_map e a₁ a₂ hmap
  have hreg₂ (β : a₂.root) : β.1 (f H₁) ≠ 0 := by
    have heq := hq (q.symm β) H₁
    rw [q.apply_symm_apply] at heq
    exact heq ▸ hreg₁ (q.symm β)
  have hpos₂' : (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂)
      (show (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) from
        ((yonedaGrp.map B₂.arrow).app (op pt)).hom)).toLinearMap.range ≤
      a₂.toSubmodule ⊔ (⨆ β : {β : a₂.root // 0 < β.1 (f H₁)},
        (rootSpace a₂ (β.1.1 : a₂ → ℝ)).toSubmodule) := by
    rw [positiveRootSpaceSum_eq_of_root_signs a₂ (f H₁) H₂ hsign]
    exact hpos₂
  have hc₁ := geometricBorel_contraction_criterion_of_positiveRootImage
    B₁ T₁ hB₁ hBclosed₁ hT₁ hSplit₁ a₁ ha₁ H₁ hreg₁ hpos₁
  have hc₂ := geometricBorel_contraction_criterion_of_positiveRootImage
    B₂ T₂ hB₂ hBclosed₂ hT₂ hSplit₂ a₂ ha₂ (f H₁) hreg₂ hpos₂'
  obtain ⟨H, hH⟩ := hsurj (H₁ : Tangent G₁)
  have hH₂ : LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := Chart G₂) p₂ H = (f H₁ : Tangent G₂) := by
    rw [← hrel, hH]
    rfl
  apply subgroupPreimages_eq_of_proper_contraction_criteria p₁ p₂
    hproper₁ hproper₂ hsm₁ hsm₂ H
  · simpa only [hH] using hc₁
  · simpa only [hH₂] using hc₂

end Langlands.RealCoveringGroups
