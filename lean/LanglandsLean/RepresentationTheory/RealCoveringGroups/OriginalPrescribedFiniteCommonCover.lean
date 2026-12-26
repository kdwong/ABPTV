import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LieGroups.ConnectedSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactRetraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrescribedCartanCorrection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientCoveringMaps
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCartanNormalization

/-!
# An original finite common cover preserving the prescribed Cartan map

When the original prescribed equivalence maps the original positive
Cartans, the actual involution correction fixes its Cartan restriction
pointwise. That same corrected equivalence defines the actual graph cover
and the full original subgroup inverse-image comparisons.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## Equality of the original connected covering inverse images

The existing pullback charts make the two original inclusions smooth.
Their actual Lie images determine their actual connected images by
exponential generation. These are the original subgroups of the same
original covering group, with their original operations and topology.
-/

section

open scoped ContDiff Manifold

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

end

/-!
## The same original compact subgroup on the common covering

The original global factors and original inducing kernels prove
connectedness of both actual compact inverse images. The actual
fixed-subgroup differential theorem and the original involution
intertwining identity identify their full Lie images. Their original
subgroups are therefore equal.
-/

section

open Topology
open scoped ContDiff Manifold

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

end

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator NNReal

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- Construct the actual original common cover without changing the
prescribed original positive Cartan restriction. All full original
subgroup inverse images and ambient covering properties are retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_finite_common_cover_preserving_cartan
    {EG₁ EG₂ EK₁ EK₂ G₁ G₂ : Type*}
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
    [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂)
    (hs₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁)
    (hi₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, EG₁) ∞ θ₁.symm)
    (hs₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂)
    (hi₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, EG₂) ∞ θ₂.symm)
    (hinv₁ : Function.Involutive θ₁) (hinv₂ : Function.Involutive θ₂)
    [CompactSpace (cartanFixedSubgroup θ₁)] [CompactSpace (cartanFixedSubgroup θ₂)]
    [ChartedSpace EK₁ (cartanFixedSubgroup θ₁)]
    [LieGroup 𝓘(ℝ, EK₁) ∞ (cartanFixedSubgroup θ₁)]
    [ChartedSpace EK₂ (cartanFixedSubgroup θ₂)]
    [LieGroup 𝓘(ℝ, EK₂) ∞ (cartanFixedSubgroup θ₂)]
    (hK₁ : ContMDiff 𝓘(ℝ, EK₁) 𝓘(ℝ, EG₁) ∞ (cartanFixedSubgroup θ₁).subtype)
    (hK₂ : ContMDiff 𝓘(ℝ, EK₂) 𝓘(ℝ, EG₂) ∞ (cartanFixedSubgroup θ₂).subtype)
    {n₁ n₂ : ℕ}
    (R₁ : G₁ →* (Matrix (Fin n₁) (Fin n₁) ℝ)ˣ)
    (R₂ : G₂ →* (Matrix (Fin n₂) (Fin n₂) ℝ)ˣ)
    (hR₁ : ContMDiff 𝓘(ℝ, EG₁) 𝓘(ℝ, Matrix (Fin n₁) (Fin n₁) ℝ) ∞ R₁)
    (hR₂ : ContMDiff 𝓘(ℝ, EG₂) 𝓘(ℝ, Matrix (Fin n₂) (Fin n₂) ℝ) ∞ R₂)
    (hRi₁ : Function.Injective R₁) (hRi₂ : Function.Injective R₂)
    (hRθ₁ : ∀ g, (R₁ (θ₁ g) : Matrix (Fin n₁) (Fin n₁) ℝ) =
      (↑((R₁ g)⁻¹) : Matrix (Fin n₁) (Fin n₁) ℝ)ᵀ)
    (hRθ₂ : ∀ g, (R₂ (θ₂ g) : Matrix (Fin n₂) (Fin n₂) ℝ) =
      (↑((R₂ g)⁻¹) : Matrix (Fin n₂) (Fin n₂) ℝ)ᵀ)
    (a₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)) [a₁.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₁ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)]
    (a₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)) [a₂.IsCartanSubalgebra]
    [IsTriangularizable ℝ a₂ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)]
    (ha₁ : ∀ X : a₁, mulAutDifferential θ₁ hs₁ hi₁
      (X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁) = -(X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (ha₂ : ∀ X : a₂, mulAutDifferential θ₂ hs₂ hi₂
      (X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂) = -(X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (hab₁ : ∀ X Y : a₁, ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁),
      (Y : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁)⁆ = 0)
    (hab₂ : ∀ X Y : a₂, ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂),
      (Y : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)⁆ = 0)
    (H₁ : a₁) (H₂ : a₂)
    (hreg₁ : ∀ α : a₁.root, α.1 H₁ ≠ 0)
    (hreg₂ : ∀ α : a₂.root, α.1 H₂ ≠ 0)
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
    (hB₁ : ∀ g : G₁, g ∈ B₁ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₁)) (-((t : ℝ) • (H₁ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))) * g *
        lieGroupExp (I := 𝓘(ℝ, EG₁)) ((t : ℝ) • (H₁ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))))))
    (hB₂ : ∀ J : a₂, (∀ α : a₂.root, α.1 J ≠ 0) →
      (∀ α : a₂.root, 0 < α.1 J ↔ 0 < α.1 H₂) →
      ∀ g : G₂, g ∈ B₂ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := 𝓘(ℝ, EG₂)) (-((t : ℝ) • (J : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))) * g *
          lieGroupExp (I := 𝓘(ℝ, EG₂)) ((t : ℝ) • (J : GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))))))
    (e₀ : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hmap₀ : a₁.map e₀.toLieHom = a₂)
    (hsign₀ : ∀ α : a₂.root,
      0 < α.1 ((e₀.ofSubalgebras a₁ a₂ hmap₀) H₁) ↔ 0 < α.1 H₂) :
    let I₁ := 𝓘(ℝ, EG₁)
    let I₂ := 𝓘(ℝ, EG₂)
    let G₁₀ := Subgroup.connectedComponentOfOne G₁
    let G₂₀ := Subgroup.connectedComponentOfOne G₂
    let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
    let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
    let : Fact (IsOpen (G₁₀ : Set G₁)) := ⟨isOpen_connectedComponent⟩
    let : Fact (IsOpen (G₂₀ : Set G₂)) := ⟨isOpen_connectedComponent⟩
    ∃ (Y : derivedSeries ℝ (GroupLieAlgebra I₂ G₂) 1)
      (e : GroupLieAlgebra I₁ G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₂ G₂),
      lieGroupExp (I := I₂) (Y : GroupLieAlgebra I₂ G₂) ∈ G₂₀ ∧
      (∀ X, e X = (LieGroups.lieAdjointEquiv (I := I₂)
        (lieGroupExp (I := I₂) (Y : GroupLieAlgebra I₂ G₂))).symm (e₀ X)) ∧
      (∀ X, e (mulAutDifferential θ₁ hs₁ hi₁ X) =
        mulAutDifferential θ₂ hs₂ hi₂ (e X)) ∧
      (∀ X : a₁, e (X : GroupLieAlgebra I₁ G₁) = e₀ (X : GroupLieAlgebra I₁ G₁)) ∧
      ∃ hmap : a₁.map e.toLieHom = a₂,
        (∀ α : a₂.root, 0 < α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ↔ 0 < α.1 H₂) ∧
        (∀ α : a₂.root, α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ≠ 0) ∧
        ∃ (r₁ : GroupLieAlgebra I₁ G₁₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₁ G₁)
          (r₂ : GroupLieAlgebra I₂ G₂₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra I₂ G₂),
          (∀ X, r₁ X = LieGroups.homLieDifferential (I := I₁) (J := I₁) G₁₀.subtype X) ∧
          (∀ X, r₂ X = LieGroups.homLieDifferential (I := I₂) (J := I₂) G₂₀.subtype X) ∧
          let e₁₀ := r₁.trans (e.trans r₂.symm)
          ∃ A : LieGroups.LieHomomorphismGraphIntegration e₁₀.toLieHom,
            let IA := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule
              (LieGroups.lieHomomorphismGraph e₁₀.toLieHom))
            let P₁ := G₁₀.subtype.comp A.sourceHom
            let P₂ := G₂₀.subtype.comp A.targetHom
            IsCoveringMap (A.sourceHom : A.Carrier → G₁₀) ∧
            IsCoveringMap (A.targetHom : A.Carrier → G₂₀) ∧
            Function.Surjective A.sourceHom ∧ Function.Surjective A.targetHom ∧
            Finite P₁.ker ∧ Finite P₂.ker ∧
            P₁.ker ≤ Subgroup.center A.Carrier ∧ P₂.ker ≤ Subgroup.center A.Carrier ∧
            IsCoveringMap (P₁ : A.Carrier → G₁) ∧ IsCoveringMap (P₂ : A.Carrier → G₂) ∧
            IsLocalDiffeomorph IA I₁ ∞ P₁ ∧ IsLocalDiffeomorph IA I₂ ∞ P₂ ∧
            IsProperMap (P₁ : A.Carrier → G₁) ∧ IsProperMap (P₂ : A.Carrier → G₂) ∧
            P₁.range = G₁₀ ∧ P₂.range = G₂₀ ∧
            Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁) ∧
            Function.Bijective (LieGroups.homLieDifferential (I := IA) (J := I₂) P₂) ∧
            (∀ X, e (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X) =
              LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X) ∧
            (cartanFixedSubgroup θ₁).comap P₁ = (cartanFixedSubgroup θ₂).comap P₂ ∧
            B₁.comap P₁ = B₂.comap P₂ ∧
            a₁.comap (LieGroups.homLieHom P₁
              (show ContMDiff IA I₁ ∞ P₁ from
                (TauCeti.isLocalDiffeomorph_subtype_val
                  (U := (⟨(G₁₀ : Set G₁), isOpen_connectedComponent⟩ :
                    TopologicalSpace.Opens G₁))).contMDiff.comp A.contMDiff_sourceHom)) =
              a₂.comap (LieGroups.homLieHom P₂
                (show ContMDiff IA I₂ ∞ P₂ from
                  (TauCeti.isLocalDiffeomorph_subtype_val
                    (U := (⟨(G₂₀ : Set G₂), isOpen_connectedComponent⟩ :
                      TopologicalSpace.Opens G₂))).contMDiff.comp A.contMDiff_targetHom)) := by
  dsimp only
  let I₁ := 𝓘(ℝ, EG₁)
  let I₂ := 𝓘(ℝ, EG₂)
  let L₁ := GroupLieAlgebra I₁ G₁
  let L₂ := GroupLieAlgebra I₂ G₂
  let G₁₀ := Subgroup.connectedComponentOfOne G₁
  let G₂₀ := Subgroup.connectedComponentOfOne G₂
  let : CompleteSpace EG₁ := FiniteDimensional.complete ℝ EG₁
  let : CompleteSpace EG₂ := FiniteDimensional.complete ℝ EG₂
  let : CompleteSpace EK₁ := FiniteDimensional.complete ℝ EK₁
  let : CompleteSpace EK₂ := FiniteDimensional.complete ℝ EK₂
  let : FiniteDimensional ℝ L₁ := inferInstanceAs (FiniteDimensional ℝ EG₁)
  let : FiniteDimensional ℝ L₂ := inferInstanceAs (FiniteDimensional ℝ EG₂)
  let : LocallyConnectedSpace G₁ := ChartedSpace.locallyConnectedSpace EG₁ G₁
  let : LocallyConnectedSpace G₂ := ChartedSpace.locallyConnectedSpace EG₂ G₂
  let : Fact (IsOpen (G₁₀ : Set G₁)) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (G₂₀ : Set G₂)) := ⟨isOpen_connectedComponent⟩
  have hpos₁ : (cartanForm (derivedLieEquiv (mulAutDifferential θ₁ hs₁ hi₁))).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ₁ hs₁ hi₁ R₁ hRi₁ hR₁.continuous hRθ₁
  have hpos₂ : (cartanForm (derivedLieEquiv (mulAutDifferential θ₂ hs₂ hi₂))).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ₂ hs₂ hi₂ R₂ hRi₂ hR₂.continuous hRθ₂
  let : HasCentralRadical ℝ L₁ :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ₁ hs₁ hi₁) hpos₁
  let : HasCentralRadical ℝ L₂ :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ₂ hs₂ hi₂) hpos₂
  have hZ₁ (Z : L₁) (hZ : Z ∈ center ℝ L₁) :
      mulAutDifferential θ₁ hs₁ hi₁ Z = -Z :=
    ha₁ ⟨Z, by
      rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := a₁)]
      apply (LieSubalgebra.mem_normalizer_iff' a₁ Z).mpr
      intro X hX
      rw [hZ X]
      exact a₁.zero_mem⟩
  have hZ₂ (Z : L₂) (hZ : Z ∈ center ℝ L₂) :
      mulAutDifferential θ₂ hs₂ hi₂ Z = -Z :=
    ha₂ ⟨Z, by
      rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := a₂)]
      apply (LieSubalgebra.mem_normalizer_iff' a₂ Z).mpr
      intro X hX
      rw [hZ X]
      exact a₂.zero_mem⟩
  let : Finite R₂.ker := by rw [R₂.ker_eq_bot_iff.mpr hRi₂]; infer_instance
  have hRd₂ : Function.Injective (LieGroups.homLieDifferential
      (I := I₂) (J := 𝓘(ℝ, Matrix (Fin n₂) (Fin n₂) ℝ)) R₂) :=
    injective_mfderiv_of_finite_ker R₂ hR₂
  obtain ⟨Y, e, hY, he, hθe, hfixed⟩ :=
    exists_original_localLieEquiv_intertwining_fixing_common_negative I₂ R₂ hR₂ hRd₂
      e₀ (mulAutDifferential θ₁ hs₁ hi₁) (mulAutDifferential θ₂ hs₂ hi₂)
      (mfderiv_one_involutive θ₁ hs₁ hinv₁) (mfderiv_one_involutive θ₂ hs₂ hinv₂)
      hpos₁ hpos₂ hZ₁ hZ₂
  have hprescribed (X : a₁) : e (X : L₁) = e₀ (X : L₁) :=
    hfixed (X : L₁) (ha₁ X) (ha₂ ((e₀.ofSubalgebras a₁ a₂ hmap₀) X))
  have hmaps : a₁.map e.toLieHom = a₁.map e₀.toLieHom := by
    ext Z
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, (hprescribed ⟨X, hX⟩).symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, hprescribed ⟨X, hX⟩⟩
  have hmap : a₁.map e.toLieHom = a₂ := hmaps.trans hmap₀
  have hrestriction : e.ofSubalgebras a₁ a₂ hmap = e₀.ofSubalgebras a₁ a₂ hmap₀ := by
    apply LieEquiv.ext
    intro X
    apply Subtype.ext
    exact hprescribed X
  have hsign (α : a₂.root) :
      0 < α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ↔ 0 < α.1 H₂ := by
    rw [hrestriction]
    exact hsign₀ α
  obtain ⟨rootEquiv, hroot, _⟩ := exists_original_rootEquiv_of_cartan_map e a₁ a₂ hmap
  have hreg (α : a₂.root) : α.1 ((e.ofSubalgebras a₁ a₂ hmap) H₁) ≠ 0 := by
    obtain ⟨β, rfl⟩ := rootEquiv.surjective α
    rw [hroot]
    exact hreg₁ β
  obtain ⟨r₁, r₂, hr₁, hr₂, A, hloc₁, hloc₂, hsurj₁, hsurj₂,
      hcov₁, hcov₂, hz₁, hz₂, hfinite₁, hfinite₂, hpair, hgraph⟩ :=
    exists_original_cartan_identityComponents_finite_common_cover n₁ n₂
      θ₁ θ₂ hs₁ hs₂ R₁ R₂ hR₁ hR₂ hRi₁ hRi₂ hRθ₁ hRθ₂ a₁ a₂ ha₁ ha₂ e
  let e₁₀ := r₁.trans (e.trans r₂.symm)
  let VA := LieGroups.lieSubalgebraModelSubmodule
    (LieGroups.lieHomomorphismGraph e₁₀.toLieHom)
  let IA := 𝓘(ℝ, VA)
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup IA ∞
  let : CompleteSpace VA := FiniteDimensional.complete ℝ VA
  let P₁ := G₁₀.subtype.comp A.sourceHom
  let P₂ := G₂₀.subtype.comp A.targetHom
  obtain ⟨hPcov₁, hPloc₁, hproper₁, hker₁, hPfin₁, hrange₁, hd₁, hchain₁⟩ :=
    identityComponent_covering_ambient_properties A.sourceHom hcov₁ hsurj₁ hloc₁ hfinite₁
  obtain ⟨hPcov₂, hPloc₂, hproper₂, hker₂, hPfin₂, hrange₂, hd₂, hchain₂⟩ :=
    identityComponent_covering_ambient_properties A.targetHom hcov₂ hsurj₂ hloc₂ hfinite₂
  let : Finite P₁.ker := hPfin₁
  let : Finite P₂.ker := hPfin₂
  have hproj₁ (X : GroupLieAlgebra IA A.Carrier) :
      LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X =
        r₁ (LieGroups.homLieDifferential (I := IA) (J := I₁) A.sourceHom X) := by
    have h := congrArg (fun D ↦ D X) hchain₁
    exact h.trans (hr₁ _).symm
  have hproj₂ (X : GroupLieAlgebra IA A.Carrier) :
      LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X =
        r₂ (LieGroups.homLieDifferential (I := IA) (J := I₂) A.targetHom X) := by
    have h := congrArg (fun D ↦ D X) hchain₂
    exact h.trans (hr₂ _).symm
  have hrel (X : GroupLieAlgebra IA A.Carrier) :
      e (LieGroups.homLieDifferential (I := IA) (J := I₁) P₁ X) =
        LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ X := by
    rw [hproj₁, hproj₂]
    exact (hgraph X).symm
  have hcompact := cartanFixedPreimages_eq_of_original_factors_and_intertwining
    P₁ P₂ hPcov₁ hPcov₂ hPloc₁ hPloc₂ θ₁ θ₂ hs₁ hi₁ hs₂ hi₂ hK₁ hK₂
      B₁ M₁ B₂ M₂ m₁ m₂ b₁ k₁ b₂ k₂ hb₁ hb₂ hBK₁ hBK₂ hm₁ hm₂ honK₁ honK₂
      e (fun X ↦ (hrel X).symm) hθe
  let J := (e.ofSubalgebras a₁ a₂ hmap) H₁
  have hB₂J := hB₂ J hreg hsign
  obtain ⟨Hhat, hHhat⟩ := hd₁.2 (H₁ : L₁)
  have hHhat₂ : LieGroups.homLieDifferential (I := IA) (J := I₂) P₂ Hhat = (J : L₂) := by
    rw [← hrel, hHhat]
    rfl
  have hborel : B₁.comap P₁ = B₂.comap P₂ :=
    subgroupPreimages_eq_of_proper_contraction_criteria P₁ P₂ hproper₁ hproper₂
      hPloc₁.contMDiff hPloc₂.contMDiff Hhat B₁ B₂
      (by rw [hHhat]; exact hB₁) (by rw [hHhat₂]; exact hB₂J)
  have hcartan := commonCartan_inverseImages_eq
    (LieGroups.homLieHom P₁ hPloc₁.contMDiff) (LieGroups.homLieHom P₂ hPloc₂.contMDiff)
      e hrel a₁ a₂ hmap
  refine ⟨Y, e, hY, he, hθe, hprescribed, hmap, hsign, hreg,
    r₁, r₂, hr₁, hr₂, A, hcov₁, hcov₂, hsurj₁, hsurj₂,
    hPfin₁, hPfin₂, ?_, ?_, hPcov₁, hPcov₂, hPloc₁, hPloc₂,
    hproper₁, hproper₂, hrange₁, hrange₂, hd₁, hd₂, hrel,
    hcompact, hborel, hcartan⟩
  · rw [hker₁]
    exact hz₁
  · rw [hker₂]
    exact hz₂

end Langlands.RealCoveringGroups
