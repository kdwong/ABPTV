import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoveringSubgroupComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential

/-!
# The same original compact subgroup on the common covering

The original global factors and original inducing kernels prove
connectedness of both actual compact inverse images. The actual
fixed-subgroup differential theorem and the original involution
intertwining identity identify their full Lie images. Their original
subgroups are therefore equal.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance commonCoverOriginalCompactRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The original compact inverse images on the common connected covering
are equal. Their connectedness is derived from the original global
factors and original simply connected inducing kernels.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem cartanFixedPreimages_eq_of_original_factors_and_intertwining
    {E G₁ G₂ EE EG₁ EG₂ EK₁ EK₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : IsCoveringMap (p₁ : E → G₁)) (hp₂ : IsCoveringMap (p₂ : E → G₂))
    (hd₁ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hd₂ : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂)
    (hs₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁)
    (hi₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁.symm)
    (hs₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂)
    (hi₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂.symm)
    [ChartedSpace EK₁ (cartanFixedSubgroup θ₁)]
    [LieGroup 𝓘(ℝ, EK₁) ∞ (cartanFixedSubgroup θ₁)]
    [ChartedSpace EK₂ (cartanFixedSubgroup θ₂)]
    [LieGroup 𝓘(ℝ, EK₂) ∞ (cartanFixedSubgroup θ₂)]
    (hj₁ : ContMDiff 𝓘(ℝ, EK₁) 𝓘(ℝ, EG₁) ∞ (cartanFixedSubgroup θ₁).subtype)
    (hj₂ : ContMDiff 𝓘(ℝ, EK₂) 𝓘(ℝ, EG₂) ∞ (cartanFixedSubgroup θ₂).subtype)
    (B₁ M₁ : Subgroup G₁) (B₂ M₂ : Subgroup G₂)
    (m₁ : B₁ →* M₁) (m₂ : B₂ →* M₂)
    [SimplyConnectedSpace m₁.ker] [LocallyPathConnectedSpace m₁.ker]
    [SimplyConnectedSpace m₂.ker] [LocallyPathConnectedSpace m₂.ker]
    (b₁ : G₁ → B₁) (k₁ : G₁ → cartanFixedSubgroup θ₁)
    (b₂ : G₂ → B₂) (k₂ : G₂ → cartanFixedSubgroup θ₂)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hBK₁ : ∀ g, (b₁ g : G₁) * (k₁ g : G₁) = g)
    (hBK₂ : ∀ g, (b₂ g : G₂) * (k₂ g : G₂) = g)
    (hm₁ : ∀ g, m₁ (b₁ g) = 1) (hm₂ : ∀ g, m₂ (b₂ g) = 1)
    (honK₁ : ∀ x : cartanFixedSubgroup θ₁, b₁ (x : G₁) = 1)
    (honK₂ : ∀ x : cartanFixedSubgroup θ₂, b₂ (x : G₂) = 1)
    (L : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hrel : ∀ X, LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ X =
      L (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X))
    (hθ : ∀ X, L (mulAutDifferential θ₁ hs₁ hi₁ X) =
      mulAutDifferential θ₂ hs₂ hi₂ (L X)) :
    (cartanFixedSubgroup θ₁).comap p₁ = (cartanFixedSubgroup θ₂).comap p₂ := by
  let : CompleteSpace EG₁ := FiniteDimensional.complete ℝ EG₁
  let : CompleteSpace EG₂ := FiniteDimensional.complete ℝ EG₂
  let : CompleteSpace EK₁ := FiniteDimensional.complete ℝ EK₁
  let : CompleteSpace EK₂ := FiniteDimensional.complete ℝ EK₂
  let : ConnectedSpace ((cartanFixedSubgroup θ₁).comap p₁) :=
    connectedSpace_covering_compact_of_original_factors p₁ hp₁ B₁
      (cartanFixedSubgroup θ₁) M₁ m₁ b₁ k₁ hb₁ hBK₁ hm₁ honK₁
  let : ConnectedSpace ((cartanFixedSubgroup θ₂).comap p₂) :=
    connectedSpace_covering_compact_of_original_factors p₂ hp₂ B₂
      (cartanFixedSubgroup θ₂) M₂ m₂ b₂ k₂ hb₂ hBK₂ hm₂ honK₂
  have hr₁ := range_mfderiv_cartanFixedSubgroup θ₁ hs₁ hi₁ hj₁
  have hr₂ := range_mfderiv_cartanFixedSubgroup θ₂ hs₂ hi₂ hj₂
  apply coveringPreimages_eq_of_connected_and_differential_preimages_eq
    p₁ p₂ hp₁ hp₂ hd₁ hd₂ (cartanFixedSubgroup θ₁) (cartanFixedSubgroup θ₂) hj₁ hj₂
  change (LieGroups.homLieDifferential (I := 𝓘(ℝ, EK₁)) (J := 𝓘(ℝ, EG₁))
    (cartanFixedSubgroup θ₁).subtype).toLinearMap.range = _ at hr₁
  change (LieGroups.homLieDifferential (I := 𝓘(ℝ, EK₂)) (J := 𝓘(ℝ, EG₂))
    (cartanFixedSubgroup θ₂).subtype).toLinearMap.range = _ at hr₂
  rw [hr₁, hr₂]
  ext X
  change (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X) ∈
      fixedLieSubalgebra (mulAutDifferential θ₁ hs₁ hi₁) ↔
    (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ X) ∈
      fixedLieSubalgebra (mulAutDifferential θ₂ hs₂ hi₂)
  simp only [mem_fixedLieSubalgebra]
  rw [hrel X, ← hθ]
  exact L.injective.eq_iff.symm

end Langlands.RealCoveringGroups
