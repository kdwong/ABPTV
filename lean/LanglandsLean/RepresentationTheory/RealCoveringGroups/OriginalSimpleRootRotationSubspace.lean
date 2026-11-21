import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAdjointInvariantSubspace

/-!
# The full original simple-root rotation preserves the other positive roots

Apply original bracket invariance to the same original positive-root sum,
then use the actual adjoint exponential theorem and actual original
normalized rotation. Preservation at every angle is a conclusion.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalSimpleRotationSubspaceRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance originalSimpleRotationFiniteDimensional
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [Group G] [TopologicalSpace G]
    [ChartedSpace HG G] : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every actual original rotation angle preserves the actual sum of
the original positive root spaces other than the selected original
simple-root line. No rotation-invariance premise is assumed.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem projected_simple_rootRotation_preserves_other_positive_root_sum
    {EG HG EK HK G K D : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff IG 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (ϑ : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra IG G) = -(X : GroupLieAlgebra IG G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i (φ α) r) :
    let S : Submodule ℝ (GroupLieAlgebra IG G) :=
      ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
    ∀ X ∈ S, ∀ t : ℝ, LieGroups.lieAdjoint (I := IG) (i (r t)) X ∈ S := by
  dsimp only
  let S : Submodule ℝ (GroupLieAlgebra IG G) :=
    ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  have hS : ∀ X ∈ S, ⁅normalizedRootGenerator (φ α), X⁆ ∈ S :=
    original_simple_root_generator_preserves_other_positive_root_sum
      a ϑ ha φ hφ hH hE hτ H₀ hreg α hSimple
  intro X hX t
  have hbase : (i (r t)) = lieGroupExp (I := IG) (t • normalizedRootGenerator (φ α)) := by
    exact (oneParameter_eq_lieGroupExp (hi.comp hr.1)
      (by simp only [Function.comp_apply, hr.2.1, map_one])
      (fun s u ↦ (congrArg i (hr.2.2.1 s u)).trans (map_mul i (r s) (r u))) t).trans
        (congrArg (fun Z ↦ lieGroupExp (I := IG) (t • Z)) hr.2.2.2)
  rw [hbase]
  exact original_lieAdjoint_exp_mem_of_bracket_invariant IG R hR hRi
    (normalizedRootGenerator (φ α)) S hS X hX t

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every actual original rotation angle preserves the actual sum of
the original positive root spaces other than the selected original
simple-root line. No rotation-invariance premise is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_simple_rootRotation_preserves_other_positive_root_sum
    {EG HG EK HK G D : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff IG 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (ϑ : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra IG G) = -(X : GroupLieAlgebra IG G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) K.subtype (φ α) r) :
    let S : Submodule ℝ (GroupLieAlgebra IG G) :=
      ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
    ∀ X ∈ S, ∀ t : ℝ, LieGroups.lieAdjoint (I := IG) (r t : G) X ∈ S := by
  exact projected_simple_rootRotation_preserves_other_positive_root_sum IG IK K.subtype hi R hR hRi
    a ϑ ha φ hφ hH hE hτ H₀ hreg α hSimple r hr

end Langlands.RealCoveringGroups
