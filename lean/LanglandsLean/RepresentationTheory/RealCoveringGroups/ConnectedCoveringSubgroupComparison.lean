import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LieGroups.ConnectedSubgroup

/-!
# Equality of the original connected covering inverse images

The existing pullback charts make the two original inclusions smooth.
Their actual Lie images determine their actual connected images by
exponential generation. These are the original subgroups of the same
original covering group, with their original operations and topology.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance connectedCoveringComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Equal original inverse-image Lie images determine equal original
connected inverse-image subgroups on the same covering group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem coveringPreimages_eq_of_connected_and_differential_preimages_eq
    {E G₁ G₂ EE EG₁ EG₂ ES₁ ES₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup ES₁] [NormedSpace ℝ ES₁] [FiniteDimensional ℝ ES₁]
    [NormedAddCommGroup ES₂] [NormedSpace ℝ ES₂] [FiniteDimensional ℝ ES₂]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : IsCoveringMap (p₁ : E → G₁)) (hp₂ : IsCoveringMap (p₂ : E → G₂))
    (hd₁ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hd₂ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (S₁ : Subgroup G₁) (S₂ : Subgroup G₂)
    [ChartedSpace ES₁ S₁] [LieGroup 𝓘(ℝ, ES₁) ∞ S₁]
    [ChartedSpace ES₂ S₂] [LieGroup 𝓘(ℝ, ES₂) ∞ S₂]
    [ConnectedSpace (S₁.comap p₁)] [ConnectedSpace (S₂.comap p₂)]
    (hi₁ : ContMDiff 𝓘(ℝ, ES₁) 𝓘(ℝ, EG₁) ∞ (S₁.subtype : S₁ → G₁))
    (hi₂ : ContMDiff 𝓘(ℝ, ES₂) 𝓘(ℝ, EG₂) ∞ (S₂.subtype : S₂ → G₂))
    (hLie : (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES₁)) (J := 𝓘(ℝ, EG₁))
          S₁.subtype).toLinearMap.range.comap
            (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁).toLinearMap =
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES₂)) (J := 𝓘(ℝ, EG₂))
          S₂.subtype).toLinearMap.range.comap
            (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂).toLinearMap) :
    S₁.comap p₁ = S₂.comap p₂ := by
  let : CompleteSpace EE := FiniteDimensional.complete ℝ EE
  let : CompleteSpace EG₁ := FiniteDimensional.complete ℝ EG₁
  let : CompleteSpace EG₂ := FiniteDimensional.complete ℝ EG₂
  let : CompleteSpace ES₁ := FiniteDimensional.complete ℝ ES₁
  let : CompleteSpace ES₂ := FiniteDimensional.complete ℝ ES₂
  let q₁ := p₁.subgroupComap S₁
  let q₂ := p₂.subgroupComap S₂
  have hq₁ : IsCoveringMap (q₁ : S₁.comap p₁ → S₁) := hp₁.restrictPreimage (S₁ : Set G₁)
  have hq₂ : IsCoveringMap (q₂ : S₂.comap p₂ → S₂) := hp₂.restrictPreimage (S₂ : Set G₂)
  let c₁ := localHomeomorphPullbackChartedSpace (V := ES₁) hq₁.isLocalHomeomorph
  let c₂ := localHomeomorphPullbackChartedSpace (V := ES₂) hq₂.isLocalHomeomorph
  let := c₁
  let := c₂
  let l₁ := localHomeomorphPullback_lieGroup (V := ES₁) q₁ hq₁.isLocalHomeomorph
  let l₂ := localHomeomorphPullback_lieGroup (V := ES₂) q₂ hq₂.isLocalHomeomorph
  let := l₁
  let := l₂
  obtain ⟨hj₁, hr₁⟩ :=
    coveringPreimage_subtype_smooth_and_differential_range p₁ hp₁ hd₁ S₁ hi₁
  obtain ⟨hj₂, hr₂⟩ :=
    coveringPreimage_subtype_smooth_and_differential_range p₂ hp₂ hd₂ S₂ hi₂
  let j₁ := (S₁.comap p₁).subtype
  let j₂ := (S₂.comap p₂).subtype
  have hrange : (LieGroups.homLieHom j₁ hj₁).range =
      (LieGroups.homLieHom j₂ hj₂).range := by
    apply LieSubalgebra.toSubmodule_injective
    exact hr₁.trans (hLie.trans hr₂.symm)
  have h := LieGroups.range_eq_of_homLieHom_range_eq j₁ j₂ hj₁ hj₂ hrange
  simpa only [j₁, j₂, Subgroup.range_subtype] using h

end Langlands.RealCoveringGroups
