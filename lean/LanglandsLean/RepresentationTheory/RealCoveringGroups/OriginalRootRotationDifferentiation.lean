import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Original left differentials along the actual normalized root rotation

The existing differentiated covariance gives the actual left-translation
description of right differentiation. The same original root rotation's
generator and addition identity identify its compact derivative with the
ordinary derivative of the original orbit function.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalRootDerivativeRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original right-translation derivative is the original left
differential applied to the actual adjoint image of its tangent vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rightTranslationDerivative_eq_left_differential_adjoint
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G → V) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (X : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I X f g =
      mfderiv I 𝓘(ℝ, V) (fun h : G ↦ f (h * g)) (1 : G)
        (LieGroups.lieAdjoint (I := I) g X) := by
  have h := rightTranslationDerivative_covariant (I := I) hf g X (1 : G)
  simp only [rightTranslationDerivative] at h
  simp only [one_mul] at h
  change mfderiv I 𝓘(ℝ, V) (fun t : G ↦ f (g * t)) 1 X =
    mfderiv I 𝓘(ℝ, V) (fun t : G ↦ f (t * g)) 1
      (LieGroups.lieAdjoint (I := I) g X) at h
  change mfderiv I 𝓘(ℝ, V) (fun t : G ↦ f (g * t)) 1 X = _
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The actual normalized compact root generator differentiates the
same original orbit function at every original rotation parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rootRotation_left_differential_eq_scalar_deriv
    {EG HG EK HK G K V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G → V) (hf : ContMDiff IG 𝓘(ℝ, V) ∞ f) (t : ℝ) :
    mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ f (h * i (r t))) (1 : G)
        (normalizedRootGenerator φ) = deriv (fun s : ℝ ↦ f (i (r s))) t := by
  let F : ℝ → V := fun s ↦ f (i (r s))
  let q : G → V := fun h ↦ f (h * i (r t))
  have hq : ContMDiff IG 𝓘(ℝ, V) ∞ q := hf.comp contMDiff_mul_right
  have hrG : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun s ↦ i (r s)) := hi.comp hr.1
  have hr₀ : i (r 0) = (1 : G) := by rw [hr.2.1, map_one]
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hq.mdifferentiableAt (x := (1 : G)) (by simp))
    (hrG.mdifferentiableAt (x := (0 : ℝ)) (by simp)) hr₀ (1 : ℝ)
  have hfun : q ∘ (fun s : ℝ ↦ i (r s)) = fun s : ℝ ↦ F (s + t) := by
    funext s
    dsimp only [q, F, Function.comp_apply]
    rw [hr.2.2.1, map_mul]
  rw [hfun, hr.2.2.2] at hchain
  have hF : ContDiff ℝ ∞ F := (hf.comp hrG).contDiff
  have hFt : HasDerivAt F (deriv F t) t :=
    (hF.differentiable (by simp) t).hasDerivAt
  have hshift : HasDerivAt (fun s : ℝ ↦ F (s + t)) (deriv F t) 0 := by
    exact HasDerivAt.comp_add_const (0 : ℝ) t (by simpa only [zero_add] using hFt)
  have hshiftMF :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ ↦ F (s + t)) 0 (1 : ℝ) = deriv F t := by
    have h := DFunLike.congr_fun hshift.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ ↦ F (s + t)) 0 (1 : ℝ) =
      (1 : ℝ) • deriv F t at h
    simpa only [one_smul] using h
  exact hchain.symm.trans hshiftMF

/-- The derivative of the original root-orbit function is
continuous, as required by the exact compact kernel integral identities.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem continuous_deriv_rootRotation_scalar
    {EG HG EK HK G K V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G → V) (hf : ContMDiff IG 𝓘(ℝ, V) ∞ f) :
    Continuous (deriv (fun s : ℝ ↦ f (i (r s)))) :=
  ((hf.comp (hi.comp hr.1)).contDiff).continuous_deriv (by simp)

end Langlands.RealCoveringGroups
