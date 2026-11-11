import LanglandsLean.RepresentationTheory.RealCoveringGroups.IdentityComponentContraction

/-!
# Common contraction curves in the original ambient groups

The actual identity-component inclusion is proper. Composing it with
the original finite covering gives a proper original ambient map, so
the full original subgroup inverse images can be compared directly.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold NNReal

namespace Langlands.RealCoveringGroups

local instance properCommonContractionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The original finite covering followed by the actual identity-
component inclusion is a proper map into the original ambient group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteCovering_identityComponent_isProperMap
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : E →* Subgroup.connectedComponentOfOne G)
    (hp : IsCoveringMap (p : E → Subgroup.connectedComponentOfOne G))
    (hsurj : Function.Surjective p) [Finite p.ker] :
    IsProperMap (((Subgroup.connectedComponentOfOne G).subtype.comp p) : E → G) :=
  isClosed_connectedComponent.isProperMap_subtypeVal.comp
    (finiteKernelCovering_isProperMap p hp hsurj)

set_option backward.isDefEq.respectTransparency false in
/-- The same actual common tangent vector identifies the full original
subgroup inverse images under the original proper smooth maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroupPreimages_eq_of_proper_contraction_criteria
    {EE EG₁ EG₂ E G₁ G₂ : Type*}
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE]
    [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [CompleteSpace EG₁]
    [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [CompleteSpace EG₂]
    [Group E] [TopologicalSpace E] [T2Space E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hproper₁ : IsProperMap (p₁ : E → G₁))
    (hproper₂ : IsProperMap (p₂ : E → G₂))
    (hsm₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hsm₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (H : GroupLieAlgebra 𝓘(ℝ, EE) E) (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    (hB₁ : ∀ g : G₁, g ∈ B₁ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₁)) (-((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)) * g *
      lieGroupExp (I := 𝓘(ℝ, EG₁)) ((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)))))
    (hB₂ : ∀ g : G₂, g ∈ B₂ ↔ IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
      lieGroupExp (I := 𝓘(ℝ, EG₂)) (-((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)) * g *
      lieGroupExp (I := 𝓘(ℝ, EG₂)) ((t : ℝ) • LieGroups.homLieDifferential
        (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H))))) :
    B₁.comap p₁ = B₂.comap p₂ := by
  ext x
  change p₁ x ∈ B₁ ↔ p₂ x ∈ B₂
  rw [hB₁, hB₂]
  let γ (t : ℝ≥0) : E :=
    lieGroupExp (I := 𝓘(ℝ, EE)) (-((t : ℝ) • H)) * x *
      lieGroupExp (I := 𝓘(ℝ, EE)) ((t : ℝ) • H)
  have h₁ := isCompact_closure_range_comp_iff_of_isProperMap p₁ hproper₁ γ
  have h₂ := isCompact_closure_range_comp_iff_of_isProperMap p₂ hproper₂ γ
  have hd₁ : @Eq EG₁ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) p₁ (1 : E) H) := by
    rfl
  have hd₂ : @Eq EG₂ (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ H)
      (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) p₂ (1 : E) H) := by
    rfl
  simpa only [γ, map_mul, lieGroupExp_naturality p₁ hsm₁,
    lieGroupExp_naturality p₂ hsm₂, map_neg, map_smul, hd₁, hd₂] using h₁.trans h₂.symm

end Langlands.RealCoveringGroups
