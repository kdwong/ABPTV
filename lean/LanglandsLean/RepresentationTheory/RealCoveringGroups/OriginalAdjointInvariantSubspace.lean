import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-!
# From actual original bracket invariance to actual adjoint invariance

The original adjoint first variation gives its linear differential
equation at every parameter. Multiplication by the opposite operator
exponential makes its derivative zero. The convergent original operator
exponential series preserves each invariant finite-dimensional subspace.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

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

local instance originalAdjointInvariantRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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
local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)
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

end Langlands.RealCoveringGroups
