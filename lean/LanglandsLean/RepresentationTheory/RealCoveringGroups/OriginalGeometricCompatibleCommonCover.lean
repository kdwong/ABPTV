import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedBorelContraction

/-!
# Common-cover geometry from the two original algebraic hypotheses

The simultaneous original constructions derive every Cartan realization,
root family, regular direction, retraction, kernel topology and global
factor used by the compatible common-cover theorem. Both original Borel
contraction criteria are derived from their original algebraic Lie images.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
  originalAlgebraicCoverTopologicalGroup
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Only the original maximal split tori, geometric Borels and compact
real forms are assumed. Construct one actual compatible finite common
cover with equal full original compact, Borel and Cartan inverse images.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_geometric_compatible_common_cover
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
      subgroupSchemePoints G₂ T₂ pt)
    (e₀ : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂) :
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
    let G₁₀ := Subgroup.connectedComponentOfOne (pt ⟶ G₁.X)
    let G₂₀ := Subgroup.connectedComponentOfOne (pt ⟶ G₂.X)
    let : LocallyConnectedSpace (pt ⟶ G₁.X) :=
      ChartedSpace.locallyConnectedSpace (Model G₁) _
    let : LocallyConnectedSpace (pt ⟶ G₂.X) :=
      ChartedSpace.locallyConnectedSpace (Model G₂) _
    let : Fact (IsOpen (G₁₀ : Set (pt ⟶ G₁.X))) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (G₂₀ : Set (pt ⟶ G₂.X))) := ⟨isOpen_connectedComponent⟩
    ∃ (a₁ : LieSubalgebra ℝ (Tangent G₁)) (hCartan₁ : a₁.IsCartanSubalgebra)
      (a₂ : LieSubalgebra ℝ (Tangent G₂)) (hCartan₂ : a₂.IsCartanSubalgebra),
      let := hCartan₁
      let := hCartan₂
      ∃ (H₁ : a₁) (H₂ : a₂) (e : Tangent G₁ ≃ₗ⁅ℝ⁆ Tangent G₂),
        (∀ α : a₁.root, α.1 H₁ ≠ 0) ∧ (∀ α : a₂.root, α.1 H₂ ≠ 0) ∧
        (∀ X : Tangent G₁, ⁅(H₁ : Tangent G₁), X⁆ = 0 ↔ X ∈ a₁) ∧
        (LieGroups.homLieDifferential (I := Chart A₁) (J := Chart G₁)
          (show (pt ⟶ A₁.X) →* (pt ⟶ G₁.X) from
            ((yonedaGrp.map T₁.arrow).app (op pt)).hom)).toLinearMap.range = a₁.toSubmodule ∧
        (LieGroups.homLieDifferential (I := Chart A₂) (J := Chart G₂)
          (show (pt ⟶ A₂.X) →* (pt ⟶ G₂.X) from
            ((yonedaGrp.map T₂.arrow).app (op pt)).hom)).toLinearMap.range = a₂.toSubmodule ∧
        (LieGroups.homLieDifferential (I := Chart C₁) (J := Chart G₁)
          (show (pt ⟶ C₁.X) →* (pt ⟶ G₁.X) from
            ((yonedaGrp.map B₁.arrow).app (op pt)).hom)).toLinearMap.range =
          a₁.toSubmodule ⊔ (⨆ α : {α : a₁.root // 0 < α.1 H₁},
            (rootSpace a₁ (α.1.1 : a₁ → ℝ)).toSubmodule) ∧
        (LieGroups.homLieDifferential (I := Chart C₂) (J := Chart G₂)
          (show (pt ⟶ C₂.X) →* (pt ⟶ G₂.X) from
            ((yonedaGrp.map B₂.arrow).app (op pt)).hom)).toLinearMap.range =
          a₂.toSubmodule ⊔ (⨆ α : {α : a₂.root // 0 < α.1 H₂},
            (rootSpace a₂ (α.1.1 : a₂ → ℝ)).toSubmodule) ∧
        (∀ X : Tangent G₁, e (mfderiv (Chart G₁) (Chart G₁) θ₁ 1 X) =
          mfderiv (Chart G₂) (Chart G₂) θ₂ 1 (e X)) ∧
        ∃ hmap : a₁.map e.toLieHom = a₂,
          (∀ α : a₂.root, 0 < α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ↔ 0 < α.1 H₂) ∧
          ∃ (Y : derivedSeries ℝ (Tangent G₂) 1) (u v : cartanFixedSubgroup θ₂),
            u ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
            v ∈ connectedComponent (1 : cartanFixedSubgroup θ₂) ∧
            (∀ X, e X = LieGroups.lieAdjoint (I := Chart G₂) (v : pt ⟶ G₂.X)
              (LieGroups.lieAdjoint (I := Chart G₂) (u : pt ⟶ G₂.X)
                ((LieGroups.lieAdjointEquiv (I := Chart G₂)
                  (lieGroupExp (I := Chart G₂) (Y : Tangent G₂))).symm (e₀ X)))) ∧
          ∃ (r₁ : GroupLieAlgebra (Chart G₁) G₁₀ ≃ₗ⁅ℝ⁆ Tangent G₁)
            (r₂ : GroupLieAlgebra (Chart G₂) G₂₀ ≃ₗ⁅ℝ⁆ Tangent G₂),
            (∀ X, r₁ X = LieGroups.homLieDifferential
              (I := Chart G₁) (J := Chart G₁) G₁₀.subtype X) ∧
            (∀ X, r₂ X = LieGroups.homLieDifferential
              (I := Chart G₂) (J := Chart G₂) G₂₀.subtype X) ∧
            let e₁₀ := r₁.trans (e.trans r₂.symm)
            ∃ A : LieGroups.LieHomomorphismGraphIntegration e₁₀.toLieHom,
              let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
                (LieGroups.lieHomomorphismGraph e₁₀.toLieHom))
              let P₁ := G₁₀.subtype.comp A.sourceHom
              let P₂ := G₂₀.subtype.comp A.targetHom
              Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
              IsCoveringMap (A.sourceHom : A.Carrier → G₁₀) ∧
              IsCoveringMap (A.targetHom : A.Carrier → G₂₀) ∧
              Finite P₁.ker ∧ Finite P₂.ker ∧
              P₁.ker ≤ Subgroup.center A.Carrier ∧ P₂.ker ≤ Subgroup.center A.Carrier ∧
              IsCoveringMap (P₁ : A.Carrier → (pt ⟶ G₁.X)) ∧
              IsCoveringMap (P₂ : A.Carrier → (pt ⟶ G₂.X)) ∧
              IsLocalDiffeomorph IA (Chart G₁) ∞ P₁ ∧
              IsLocalDiffeomorph IA (Chart G₂) ∞ P₂ ∧
              IsProperMap (P₁ : A.Carrier → (pt ⟶ G₁.X)) ∧
              IsProperMap (P₂ : A.Carrier → (pt ⟶ G₂.X)) ∧
              P₁.range = G₁₀ ∧ P₂.range = G₂₀ ∧
              (∀ X, e (LieGroups.homLieDifferential (I := IA) (J := Chart G₁) P₁ X) =
                LieGroups.homLieDifferential (I := IA) (J := Chart G₂) P₂ X) ∧
              (cartanFixedSubgroup θ₁).comap P₁ = (cartanFixedSubgroup θ₂).comap P₂ ∧
              (subgroupSchemePoints G₁ B₁ pt).comap P₁ =
                (subgroupSchemePoints G₂ B₂ pt).comap P₂ ∧
              a₁.toSubmodule.comap (LieGroups.homLieDifferential
                (I := IA) (J := Chart G₁) P₁).toLinearMap =
                a₂.toSubmodule.comap (LieGroups.homLieDifferential
                  (I := IA) (J := Chart G₂) P₂).toLinearMap := by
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
  obtain ⟨Y, u, v, e, hY, hu, hv, he, hθe, hmap, hsign, hregTarget,
      r₁, r₂, hr₁, hr₂, A, hcov₁, hcov₂, hsurj₁, hsurj₂,
      hPfin₁, hPfin₂, hz₁, hz₂, hPcov₁, hPcov₂, hPloc₁, hPloc₂,
      hproper₁, hproper₂, hrange₁, hrange₂, hd₁, hd₂, hrel,
      hcompact, hborel, hcartan⟩ :=
    exists_original_compatible_finite_common_cover θ₁ θ₂ hs₁ hi₁ hs₂ hi₂
      hinv₁ hinv₂ hK₁ hK₂ R₁ R₂ hR₁ hR₂ hRi₁ hRi₂ hRθ₁ hRθ₂
      a₁ a₂ ha₁ ha₂ hab₁ hab₂ φ₂ rot₂ hφ₂ hrot₂ f₂ hf₂ hdf₂
      H₁ H₂ hH₁ hreg₂ Q₁ M₁ Q₂ M₂ m₁ m₂ b₁ k₁ b₂ k₂
      hbs₁.continuous hbs₂.continuous (fun g ↦ (hbk₁ g).1) (fun g ↦ (hbk₂ g).1)
      (fun g ↦ (hbk₁ g).2.1) (fun g ↦ (hbk₂ g).2.1)
      (fun x ↦ (honK₁ x).1) (fun x ↦ (honK₂ x).1) hcrit₁ hcrit₂ e₀
  refine ⟨a₁, hCartan₁, a₂, hCartan₂, H₁, H₂, e,
    hreg₁, hreg₂, hH₁, hrangeT₁, hrangeT₂, hCimage₁, hCimage₂, hθe,
    hmap, hsign, Y, u, v, hu, hv, he, r₁, r₂, hr₁, hr₂, A,
    hsurj₁, hsurj₂, hcov₁, hcov₂, hPfin₁, hPfin₂, hz₁, hz₂,
    hPcov₁, hPcov₂, hPloc₁, hPloc₂, hproper₁, hproper₂, hrange₁, hrange₂,
    hrel, hcompact, hborel, ?_⟩
  exact congrArg LieSubalgebra.toSubmodule hcartan

end Langlands.RealCoveringGroups
