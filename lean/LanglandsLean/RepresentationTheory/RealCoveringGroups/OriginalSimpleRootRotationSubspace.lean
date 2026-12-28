import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.CompactAdjointVariation
import Mathlib.Tactic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical

/-!
# The full original simple-root rotation preserves the other positive roots

Apply original bracket invariance to the same original positive-root sum,
then use the actual adjoint exponential theorem and actual original
normalized rotation. Preservation at every angle is a conclusion.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-!
## From actual original bracket invariance to actual adjoint invariance

The original adjoint first variation gives its linear differential
equation at every parameter. Multiplication by the opposite operator
exponential makes its derivative zero. The convergent original operator
exponential series preserves each invariant finite-dimensional subspace.
-/

section

open LieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The actual continuous operator exponential preserves every original
invariant submodule in a finite-dimensional real normed space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem continuousLinearMap_exp_apply_mem_of_invariant
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V]
    (A : V →L[ℝ] V) (S : Submodule ℝ V)
    (hS : ∀ X ∈ S, A X ∈ S) (X : V) (hX : X ∈ S) (t : ℝ) :
    NormedSpace.exp (t • A) X ∈ S := by
  have hclosed : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  have hp (n : ℕ) : ((t • A) ^ n) X ∈ S := by
    induction n with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_apply] using hX
    | succ n hn =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply]
      exact S.smul_mem t (hS _ hn)
  let ev : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V X
  have hseries := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    ev.toAddMonoidHom ev.continuous
  change HasSum (fun n : ℕ ↦ ev (((n.factorial : ℝ)⁻¹) • (t • A) ^ n))
    (ev (NormedSpace.exp (t • A))) at hseries
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (((t • A) ^ n) X))
      (NormedSpace.exp (t • A) X) := by
    simpa only [map_smul, ev, ContinuousLinearMap.apply_apply] using hseries
  rw [← hsum.tsum_eq]
  exact tsum_mem hclosed fun n ↦ S.smul_mem _ (hp n)

section OriginalGroup

variable {E H G D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)

local instance : NormedAddCommGroup (GroupLieAlgebra I G) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance : NormedSpace ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (NormedSpace ℝ E)
attribute [local instance] finiteDimensionalGroupLieAlgebra
local instance : CompleteSpace (GroupLieAlgebra I G) :=
  inferInstanceAs (CompleteSpace E)

include R hR hRi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The actual original adjoint exponential is the actual exponential
of the original adjoint Lie operator. The identity is derived from the
original faithful differential and actual original adjoint first variation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_lieAdjoint_exp_eq_operatorExp
    (Z X : GroupLieAlgebra I G) (t : ℝ) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (GroupLieAlgebra I G) Z)) X := by
  let A : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G := LinearMap.toContinuousLinearMap
    (LieAlgebra.ad ℝ (GroupLieAlgebra I G) Z)
  let u : ℝ → GroupLieAlgebra I G := fun s ↦
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (s • Z)) X
  let : Finite R.ker := by
    rw [R.ker_eq_bot hRi]
    infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I) (J := 𝓘(ℝ, D)) R) := injective_mfderiv_of_finite_ker R hR
  have hvar := continuous_lieAdjoint_and_hasDerivAt_of_injective_differential R hR hRd
  have hd (s : ℝ) : HasDerivAt u (A (u s)) s := by
    have h₀ := hvar.2 Z (u s)
    have hfun : (fun v : ℝ ↦ LieGroups.lieAdjoint (I := I)
        (lieGroupExp (I := I) ((v - s) • Z)) (u s)) = u := by
      funext v
      change ((LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) ((v - s) • Z))).comp
        (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (s • Z)))) X =
          LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (v • Z)) X
      rw [← LieGroups.lieAdjoint_mul, ← lieGroupExp_smul_add, sub_add_cancel]
    have h := h₀.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    change HasDerivAt (fun v : ℝ ↦ LieGroups.lieAdjoint (I := I)
      (lieGroupExp (I := I) ((v - s) • Z)) (u s)) ((1 : ℝ) • ⁅Z, u s⁆) s at h
    rw [one_smul] at h
    rw [hfun] at h
    exact h
  have hzero (s : ℝ) : HasDerivAt
      (fun v : ℝ ↦ NormedSpace.exp (v • (-A)) (u v)) 0 s := by
    have h := (hasDerivAt_exp_smul_const (-A) s).clm_apply (hd s)
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply,
      map_neg, neg_add_cancel] using h
  have hu₀ : u 0 = X := by
    simp only [u, zero_smul, lieGroupExp_zero, LieGroups.lieAdjoint_one,
      ContinuousLinearMap.id_apply]
  have hconstant : NormedSpace.exp (t • (-A)) (u t) = X := by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
      (fun s ↦ (hzero s).deriv) t (0 : ℝ)
    simpa only [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, hu₀] using h
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • A)).neg_right
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  have h := congrArg (fun Y : GroupLieAlgebra I G ↦ NormedSpace.exp (t • A) Y) hconstant
  simpa only [← ContinuousLinearMap.mul_apply, hinv, ContinuousLinearMap.one_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- Actual original bracket invariance implies preservation by the
actual original adjoint exponential at every real parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_lieAdjoint_exp_mem_of_bracket_invariant
    (Z : GroupLieAlgebra I G) (S : Submodule ℝ (GroupLieAlgebra I G))
    (hS : ∀ Y ∈ S, ⁅Z, Y⁆ ∈ S)
    (X : GroupLieAlgebra I G) (hX : X ∈ S) (t : ℝ) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X ∈ S := by
  rw [original_lieAdjoint_exp_eq_operatorExp I R hR hRi]
  exact continuousLinearMap_exp_apply_mem_of_invariant
    (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (GroupLieAlgebra I G) Z)) S hS X hX t

end OriginalGroup

end

open LieAlgebra LieModule

attribute [local instance] finiteDimensionalGroupLieAlgebra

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
