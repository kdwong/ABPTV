import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection

/-!
# Every original rotation angle fixes the original Cartan root kernel

The original Cartan involution gives both zero root brackets. Their
difference is the actual compact generator. Its actual original
one-parameter subgroup is the original exponential, whose adjoint action
fixes every commuting tangent vector in the original faithful realization.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalRootKernelRotationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The actual original normalized root rotation fixes the full original
Cartan root kernel pointwise at every angle, including central directions.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem projected_rootRotation_fixes_cartan_root_kernel
    {EG HG EK HK G K D : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff IG 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    (ϑ : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra IG G) = -(X : GroupLieAlgebra IG G))
    (α : a →ₗ[ℝ] ℝ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hE : φ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    (X : a) (hX : α X = 0) (t : ℝ) :
    LieGroups.lieAdjoint (I := IG) (i (r t)) (X : GroupLieAlgebra IG G) =
      (X : GroupLieAlgebra IG G) := by
  have hEX : ⁅(X : GroupLieAlgebra IG G), φ sl2E⁆ = 0 := by
    have h := (mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mp hE X
    change ⁅(X : GroupLieAlgebra IG G), φ sl2E⁆ = α X • φ sl2E at h
    simpa only [hX, zero_smul] using h
  have hF := original_normalizedRootHom_lower_weight a ϑ ha (α : a → ℝ) φ hE hτ
  have hFX : ⁅(X : GroupLieAlgebra IG G), φ sl2F⁆ = 0 := by
    have h := (mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mp hF X
    change ⁅(X : GroupLieAlgebra IG G), φ sl2F⁆ = (-α X) • φ sl2F at h
    simpa only [hX, neg_zero, zero_smul] using h
  have hXZ : ⁅(X : GroupLieAlgebra IG G), normalizedRootGenerator φ⁆ = 0 := by
    rw [normalizedRootGenerator_eq, lie_sub, hEX, hFX, sub_self]
  have hbase : (i (r t)) = lieGroupExp (I := IG) (t • normalizedRootGenerator φ) := by
    exact (oneParameter_eq_lieGroupExp (hi.comp hr.1)
      (by simp only [Function.comp_apply, hr.2.1, map_one])
      (fun s u ↦ (congrArg i (hr.2.2.1 s u)).trans (map_mul i (r s) (r u))) t).trans
        (congrArg (fun Z ↦ lieGroupExp (I := IG) (t • Z)) hr.2.2.2)
  rw [hbase]
  apply lieAdjoint_lieGroupExp_eq_self_of_lie_eq_zero_of_faithful R hR hRi
  rw [lie_smul, hXZ, smul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The actual original normalized root rotation fixes the full original
Cartan root kernel pointwise at every angle, including central directions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_rootRotation_fixes_cartan_root_kernel
    {EG HG EK HK G D : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (K : Subgroup G) (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K]
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff IG 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
    (ϑ : GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra IG G) = -(X : GroupLieAlgebra IG G))
    (α : a →ₗ[ℝ] ℝ)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hE : φ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) K.subtype φ r)
    (X : a) (hX : α X = 0) (t : ℝ) :
    LieGroups.lieAdjoint (I := IG) (r t : G) (X : GroupLieAlgebra IG G) =
      (X : GroupLieAlgebra IG G) := by
  exact projected_rootRotation_fixes_cartan_root_kernel IG IK K.subtype hi R hR hRi
    a ϑ ha α φ hE hτ r hr X hX t

end Langlands.RealCoveringGroups
