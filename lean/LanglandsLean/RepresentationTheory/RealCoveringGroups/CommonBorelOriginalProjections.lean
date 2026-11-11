import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The actual common Borel projections and original differential image

The first original covering supplies the atlas on its literal Borel
inverse image. Equality with the second original inverse image gives
the second restricted projection on this same subgroup. Both original
inclusion squares and the original first Borel Lie image are retained.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance commonBorelProjectionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The actual original common Borel has both smooth restricted
projections, their commuting inclusion squares, and precisely the
original first Borel Lie image under the first ambient projection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonBorel_original_projections_and_differential_image
    {EE EG₁ EG₂ EB₁ EB₂ E G₁ G₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EB₁] [NormedSpace ℝ EB₁] [CompleteSpace EB₁]
    [FiniteDimensional ℝ EB₁]
    [NormedAddCommGroup EB₂] [NormedSpace ℝ EB₂] [CompleteSpace EB₂]
    [FiniteDimensional ℝ EB₂]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (P₁ : E →* G₁) (P₂ : E →* G₂)
    (hP₁ : IsCoveringMap (P₁ : E → G₁))
    (hdP₁ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ P₁)
    (hP₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ P₂)
    (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    [ChartedSpace EB₁ B₁] [LieGroup 𝓘(ℝ, EB₁) ∞ B₁]
    [ChartedSpace EB₂ B₂] [LieGroup 𝓘(ℝ, EB₂) ∞ B₂]
    (hi₁ : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EG₁) ∞ B₁.subtype)
    (hi₂ : ContMDiff 𝓘(ℝ, EB₂) 𝓘(ℝ, EG₂) ∞ B₂.subtype)
    (hB : B₁.comap P₁ = B₂.comap P₂) :
    let Bh := B₁.comap P₁
    let q₁ := P₁.subgroupComap B₁
    let hq₁ : IsCoveringMap (q₁ : Bh → B₁) :=
      hP₁.restrictPreimage (B₁ : Set G₁)
    let charts := localHomeomorphPullbackChartedSpace (V := EB₁) hq₁.isLocalHomeomorph
    let := charts
    let lie := localHomeomorphPullback_lieGroup (V := EB₁) q₁ hq₁.isLocalHomeomorph
    let := lie
    let q₂ := (P₂.subgroupComap B₂).comp (MulEquiv.subgroupCongr hB).toMonoidHom
    ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EE) ∞ Bh.subtype ∧
      ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₁) ∞ q₁ ∧
      ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₂) ∞ q₂ ∧
      B₁.subtype.comp q₁ = P₁.comp Bh.subtype ∧
      B₂.subtype.comp q₂ = P₂.comp Bh.subtype ∧
      ((LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁).comp
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EE))
          Bh.subtype)).toLinearMap.range =
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁))
          B₁.subtype).toLinearMap.range := by
  dsimp only
  let Bh := B₁.comap P₁
  let q₁ := P₁.subgroupComap B₁
  have hq₁ : IsCoveringMap (q₁ : Bh → B₁) := hP₁.restrictPreimage (B₁ : Set G₁)
  let charts := localHomeomorphPullbackChartedSpace (V := EB₁) hq₁.isLocalHomeomorph
  let := charts
  let lie := localHomeomorphPullback_lieGroup (V := EB₁) q₁ hq₁.isLocalHomeomorph
  let := lie
  let q₂ := (P₂.subgroupComap B₂).comp (MulEquiv.subgroupCongr hB).toMonoidHom
  obtain ⟨hi, _⟩ := coveringPreimage_subtype_smooth_and_differential_range
    P₁ hP₁ hdP₁ B₁ hi₁
  have hqd : IsLocalDiffeomorph 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₁) ∞ q₁ :=
    localHomeomorphPullback_isLocalDiffeomorph (V := EB₁) hq₁.isLocalHomeomorph
  have hq₂c : Continuous q₂ :=
    (hP₂.continuous.comp continuous_subtype_val).subtype_mk _
  have hq₂s : ContMDiff 𝓘(ℝ, EB₁) 𝓘(ℝ, EB₂) ∞ q₂ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q₂ hq₂c
  have hc₁ : B₁.subtype.comp q₁ = P₁.comp Bh.subtype := rfl
  have hc₂ : B₂.subtype.comp q₂ = P₂.comp Bh.subtype := by
    ext x
    rfl
  let dq₁ := LieGroups.homLieDifferential
    (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EB₁)) q₁
  let di₁ := LieGroups.homLieDifferential
    (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EG₁)) B₁.subtype
  have hdq₁ : Function.Surjective dq₁ :=
    ((hqd (1 : Bh)).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hchain : (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) P₁).comp
        (LieGroups.homLieDifferential
          (I := 𝓘(ℝ, EB₁)) (J := 𝓘(ℝ, EE)) Bh.subtype) = di₁.comp dq₁ := by
    rw [← LieGroups.homLieDifferential_comp Bh.subtype P₁ hi hdP₁.contMDiff,
      ← hc₁, LieGroups.homLieDifferential_comp q₁ B₁.subtype hqd.contMDiff hi₁]
  refine ⟨hi, hqd.contMDiff, hq₂s, hc₁, hc₂, ?_⟩
  rw [hchain]
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨dq₁ Y, rfl⟩
  · rintro ⟨Y, rfl⟩
    obtain ⟨Z, hZ⟩ := hdq₁ Y
    exact ⟨Z, congrArg di₁ hZ⟩

end Langlands.RealCoveringGroups
