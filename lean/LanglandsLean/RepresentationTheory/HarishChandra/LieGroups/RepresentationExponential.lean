import LieGroups.LinearLieAlgebra
import LieGroups.LieII
import LieGroups.ConnectedGeneration
import LieGroups.ExponentialLocalChart
import Mathlib.Analysis.SpecialFunctions.Exponential
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential

/-! # Exponentials and differentials of finite-dimensional representations -/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false

section AnalyticAux
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The derivative of a differentiable one-parameter subgroup in a real normed algebra is left multiplication by its derivative at zero.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem hasDerivAt_oneParameter_algebra (f : ℝ → A) (D : A)
    (hm : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hd : HasDerivAt f D 0) (t : ℝ) : HasDerivAt f (f t * D) t := by
  have ht0 : HasDerivAt (fun s : ℝ => f (t + s)) (f t * D) 0 := by
    convert hd.const_mul (f t) using 1
    funext s
    exact hm t s
  have ht0' : HasDerivAt (fun s : ℝ => f (t + s)) (f t * D) (-t + t) := by
    simpa only [neg_add_cancel] using ht0
  have hs := ht0'.comp_const_add (-t) t
  simpa only [add_neg_cancel_left] using hs

/-- A differentiable one-parameter subgroup in a complete real normed algebra is the actual exponential of its derivative at zero.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem oneParameter_algebra_eq_exp (f : ℝ → A) (D : A)
    (h0 : f 0 = 1) (hm : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hd : HasDerivAt f D 0) (t : ℝ) : f t = NormedSpace.exp (t • D) := by
  have hf (s : ℝ) := hasDerivAt_oneParameter_algebra f D hm hd s
  have hg (s : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • D))
      ((-D) * NormedSpace.exp ((-s) • D)) s := by
    simpa only [smul_neg, neg_smul] using
      (hasDerivAt_exp_smul_const' (-D) s)
  have hp (s : ℝ) : HasDerivAt
      (fun u : ℝ => f u * NormedSpace.exp ((-u) • D)) 0 s := by
    convert (hf s).mul (hg s) using 1
    · rfl
    · simp [mul_assoc]
  have he := is_const_of_deriv_eq_zero (fun s => (hp s).differentiableAt)
    (fun s => (hp s).deriv) t 0
  have hprod : f t * NormedSpace.exp ((-t) • D) = 1 := by
    simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, h0, one_mul] using he
  have hinv : NormedSpace.exp ((-t) • D) * NormedSpace.exp (t • D) = 1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl (t • D)).neg_left)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
      neg_add_cancel, NormedSpace.exp_zero]
  calc
    f t = f t * (NormedSpace.exp ((-t) • D) * NormedSpace.exp (t • D)) := by
      rw [hinv, mul_one]
    _ = (f t * NormedSpace.exp ((-t) • D)) * NormedSpace.exp (t • D) :=
      (mul_assoc _ _ _).symm
    _ = NormedSpace.exp (t • D) := by rw [hprod, one_mul]

end AnalyticAux

section UnitsExponential

attribute [local instance] LieRing.ofAssociativeRing

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- The exponential in the unit group is the exponential in the underlying
Banach algebra under the usual identification of the tangent space. -/
theorem units_val_lieGroupExp (v : GroupLieAlgebra 𝓘(ℝ, B) Bˣ) :
    ((lieGroupExp (I := 𝓘(ℝ, B)) v : Bˣ) : B) =
      NormedSpace.exp (LieGroups.unitsLieAlgebraEquiv v) := by
  let J := 𝓘(ℝ, B)
  obtain ⟨c, ⟨hc, hc0, hcm, hcd⟩, _⟩ := exists_unique_smooth_oneParameter (I := J) v
  have h1 := oneParameter_eq_lieGroupExp hc hc0 hcm (1 : ℝ)
  rw [one_smul, hcd] at h1
  rw [← h1]
  let f : ℝ → B := Units.val ∘ c
  have hv : ContMDiff J J ∞ (Units.val : Bˣ → B) := Units.contMDiff_val
  have hf : ContMDiff 𝓘(ℝ, ℝ) J ∞ f := hv.comp hc
  have he := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hv.mdifferentiableAt (x := (1 : Bˣ)) (by simp))
    (hc.mdifferentiableAt (by simp)) hc0 (1 : ℝ)
  change @Eq B (mfderiv 𝓘(ℝ, ℝ) J f 0 (1 : ℝ))
    (mfderiv J J (Units.val : Bˣ → B) (1 : Bˣ) (mfderiv 𝓘(ℝ, ℝ) J c 0 (1 : ℝ))) at he
  rw [hcd] at he
  have hd : @Eq B (mfderiv 𝓘(ℝ, ℝ) J f 0 (1 : ℝ)) (LieGroups.unitsLieAlgebraEquiv v) :=
    he.trans (DFunLike.congr_fun
      (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := B)) v).symm
  have hfd := (mdifferentiableAt_iff_differentiableAt.mp
    (hf.mdifferentiableAt (x := (0 : ℝ)) (by simp))).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv] at hfd
  have h := oneParameter_algebra_eq_exp f (LieGroups.unitsLieAlgebraEquiv v)
    (by change (c 0 : B) = 1; rw [hc0]; rfl)
    (by intro s t; change (c (s + t) : B) = _; rw [hcm]; rfl)
    (hd ▸ hfd) 1
  rw [one_smul] at h
  exact h

end UnitsExponential

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

local instance linearIntegrationCompleteSpace : CompleteSpace V :=
  FiniteDimensional.complete ℂ V

/-- The existing finite-dimensional complex endomorphism algebra equivalence, with real scalar restriction, preserves the commutator Lie bracket.

Blueprint: harish_chandra.differentiating_actions, unitary_shimura.linear_rank_one_integration
-/
def complexContinuousEndLieEquiv : (V →L[ℂ] V) ≃ₗ⁅ℝ⁆ Module.End ℂ V :=
  ((Module.End.toContinuousLinearMap V : Module.End ℂ V ≃ₐ[ℂ] (V →L[ℂ] V)).symm.restrictScalars ℝ).toLieEquiv

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

/-- The actual differential of a given smooth complex representation, followed by the existing units tangent and endomorphism equivalences.

Blueprint: harish_chandra.differentiating_actions, unitary_shimura.linear_rank_one_integration
-/
def smoothRepresentationLieHom (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R) :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ V :=
  complexContinuousEndLieEquiv.toLieHom.comp
    (LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom R hR))

end Langlands.RealCoveringGroups
