import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringProperness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LieGroups.HomomorphismDifferential

/-!
# The original full subgroup inverse images from contraction curves

The original finite covering projections are proper. The same original
conjugation curve on the common group has relatively compact image
under one projection exactly when it has relatively compact image
under the other. Exponential naturality identifies the original curves.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold NNReal

namespace Langlands.RealCoveringGroups

local instance commonContractionComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- A proper original projection preserves and reflects compactness of
the closure of the range of an arbitrary original parametrized family.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isCompact_closure_range_comp_iff_of_isProperMap
    {T E G : Type*} [TopologicalSpace E] [TopologicalSpace G]
    [T2Space E] [T2Space G] (p : E → G) (hp : IsProperMap p) (γ : T → E) :
    IsCompact (closure (Set.range (fun t ↦ p (γ t)))) ↔
      IsCompact (closure (Set.range γ)) := by
  have hrange : Set.range (fun t ↦ p (γ t)) = p '' Set.range γ := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  rw [hrange]
  exact isCompact_closure_image_iff_of_isProperMap p hp (Set.range γ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original full subgroup inverse images are equal when their
original contraction criteria correspond to the same actual common
tangent vector. No connectedness of those subgroups is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroupPreimages_eq_of_original_contraction_criteria
    {EE EG₁ EG₂ E G₁ G₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : IsCoveringMap (p₁ : E → G₁)) (hp₂ : IsCoveringMap (p₂ : E → G₂))
    (hsurj₁ : Function.Surjective p₁) (hsurj₂ : Function.Surjective p₂)
    [Finite p₁.ker] [Finite p₂.ker]
    (hsm₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hsm₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (H : GroupLieAlgebra 𝓘(ℝ, EE) E)
    (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    (hB₁ : ∀ g : G₁, g ∈ B₁ ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := 𝓘(ℝ, EG₁))
            (-((t : ℝ) • LieGroups.homLieDifferential
              (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)) * g *
          lieGroupExp (I := 𝓘(ℝ, EG₁))
            ((t : ℝ) • LieGroups.homLieDifferential
              (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)))))
    (hB₂ : ∀ g : G₂, g ∈ B₂ ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := 𝓘(ℝ, EG₂))
            (-((t : ℝ) • LieGroups.homLieDifferential
              (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)) * g *
          lieGroupExp (I := 𝓘(ℝ, EG₂))
            ((t : ℝ) • LieGroups.homLieDifferential
              (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H))))) :
    B₁.comap p₁ = B₂.comap p₂ := by
  have hproper₁ := finiteKernelCovering_isProperMap p₁ hp₁ hsurj₁
  have hproper₂ := finiteKernelCovering_isProperMap p₂ hp₂ hsurj₂
  ext x
  let γ (t : ℝ≥0) : E :=
    lieGroupExp (I := 𝓘(ℝ, EE)) (-((t : ℝ) • H)) * x *
      lieGroupExp (I := 𝓘(ℝ, EE)) ((t : ℝ) • H)
  have heq₁ := isCompact_closure_range_comp_iff_of_isProperMap p₁ hproper₁ γ
  have heq₂ := isCompact_closure_range_comp_iff_of_isProperMap p₂ hproper₂ γ
  change p₁ x ∈ B₁ ↔ p₂ x ∈ B₂
  rw [hB₁, hB₂]
  have hcurve := heq₁.trans heq₂.symm
  have hd₁ : @Eq EG₁ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) p₁ (1 : E) H) := by
    rfl
  have hd₂ : @Eq EG₂ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) p₂ (1 : E) H) := by
    rfl
  simpa only [γ, map_mul, lieGroupExp_naturality p₁ hsm₁,
    lieGroupExp_naturality p₂ hsm₂, map_neg, map_smul, hd₁, hd₂] using hcurve

end Langlands.RealCoveringGroups
