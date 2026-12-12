import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneVectorKernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The exact compact rank-one kernel at positive odd integral parameters

At parameter 2n+1 the compact kernel is sin(t)^(2n). Two ordinary
primitive functions give its exact Cartan and positive-root covariance
identities. The kernel has strictly positive compact integral for every n.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.RealCoveringGroups

/-- The real rank-one parameter whose kernel has the even exponent $2n$. -/
def oddSineParameter (n : ℕ) : ℝ := ((2 * n + 1 : ℕ) : ℝ)

theorem oddSineParameter_pos (n : ℕ) : 0 < oddSineParameter n := by
  unfold oddSineParameter
  positivity

theorem oddSineParameter_sub_one (n : ℕ) : oddSineParameter n - 1 = ((2 * n : ℕ) : ℝ) := by
  norm_num [oddSineParameter]

theorem oddSineParameter_add_one (n : ℕ) : oddSineParameter n + 1 = ((2 * n + 2 : ℕ) : ℝ) := by
  norm_num [oddSineParameter]
  ring

theorem evenSineParameter_half_succ (n : ℕ) : ((2 * n + 2 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) := by
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- The original Cartan covariance integrand is the derivative of the
explicit compact rank-one primitive, with its scalar correction term.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_evenSineKernel_cartan_primitive
    (n : ℕ) (F F' : ℝ → ℂ) (t : ℝ) (hF : HasDerivAt F (F' t) t) :
    HasDerivAt (fun u : ℝ ↦
      2 * (Real.sin u : ℂ) ^ (2 * n + 1) * (Real.cos u : ℂ) * F u)
      ((Real.sin t : ℂ) ^ (2 * n) *
        ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ) + ((2 * n : ℕ) : ℂ)) * F t +
          (Real.sin (2 * t) : ℂ) * F' t)) t := by
  let S : ℂ := Real.sin t
  let C : ℂ := Real.cos t
  have hs := (Real.hasDerivAt_sin t).ofReal_comp
  have hc := (Real.hasDerivAt_cos t).ofReal_comp
  have hpow : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 1))
      (((2 * n + 1 : ℕ) : ℂ) * S ^ (2 * n) * C) t := by
    have h := hs.pow (2 * n + 1)
    change HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 1))
      (((2 * n + 1 : ℕ) : ℂ) * S ^ (2 * n + 1 - 1) * C) t at h
    simpa only [Nat.add_sub_cancel] using h
  simp only [Complex.ofReal_neg] at hc
  have hp := ((hpow.const_mul (2 : ℂ)).mul hc).mul hF
  have hsin : (Real.sin (2 * t) : ℂ) = 2 * S * C := by
    rw [Real.sin_two_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rfl
  have hcos : (Real.cos (2 * t) : ℂ) = 2 * C ^ 2 - 1 := by
    rw [Real.cos_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    rfl
  have hsc : S ^ 2 + C ^ 2 = 1 := by
    change (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have hp₁ : S ^ (2 * n + 1) = S ^ (2 * n) * S := pow_succ _ _
  change HasDerivAt
    (fun u : ℝ ↦ 2 * (Real.sin u : ℂ) ^ (2 * n + 1) * (Real.cos u : ℂ) * F u)
    ((2 * (((2 * n + 1 : ℕ) : ℂ) * S ^ (2 * n) * C) * C +
      2 * S ^ (2 * n + 1) * (-S)) * F t +
      (2 * S ^ (2 * n + 1) * C) * F' t) t at hp
  apply hp.congr_deriv
  change _ = S ^ (2 * n) *
    ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ) + ((2 * n : ℕ) : ℂ)) * F t +
      (Real.sin (2 * t) : ℂ) * F' t)
  rw [hsin, hcos, hp₁]
  push_cast
  linear_combination -(2 : ℂ) * S ^ (2 * n) * F t * hsc

set_option maxHeartbeats 1200000 in
/-- The original positive-root covariance integrand is the derivative
of the explicit second compact rank-one primitive.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_evenSineKernel_root_primitive
    (n : ℕ) (F F' : ℝ → ℂ) (t : ℝ) (hF : HasDerivAt F (F' t) t) :
    HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 2) * F u)
      ((Real.sin t : ℂ) ^ (2 * n) *
        ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t +
          (Real.sin t : ℂ) ^ 2 * F' t)) t := by
  let S : ℂ := Real.sin t
  let C : ℂ := Real.cos t
  have hs := (Real.hasDerivAt_sin t).ofReal_comp
  have hpow : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 2))
      (((2 * n + 2 : ℕ) : ℂ) * S ^ (2 * n + 1) * C) t := by
    have h := hs.pow (2 * n + 2)
    change HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 2))
      (((2 * n + 2 : ℕ) : ℂ) * S ^ (2 * n + 2 - 1) * C) t at h
    simpa only [show 2 * n + 2 - 1 = 2 * n + 1 by omega] using h
  have hp := hpow.mul hF
  have hsin : (Real.sin (2 * t) : ℂ) = 2 * S * C := by
    rw [Real.sin_two_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rfl
  have hp₁ : S ^ (2 * n + 1) = S ^ (2 * n) * S := pow_succ _ _
  have hp₂ : S ^ (2 * n + 2) = S ^ (2 * n) * S ^ 2 := pow_add _ _ _
  change HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * n + 2) * F u)
    ((((2 * n + 2 : ℕ) : ℂ) * S ^ (2 * n + 1) * C) * F t +
      S ^ (2 * n + 2) * F' t) t at hp
  apply hp.congr_deriv
  change _ = S ^ (2 * n) *
    ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t + S ^ 2 * F' t)
  rw [hsin, hp₁, hp₂]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
/-- The exact Cartan covariance integral for every positive odd integral
parameter follows from the original primitive and its zero endpoints.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_cartan_integral
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) * F t +
        (Real.sin (2 * t) : ℂ) * F' t)) =
      -((2 * n : ℕ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F t := by
  simpa only [oddSineParameter_sub_one, oddSineParameter_add_one, evenSineParameter_half_succ,
    Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast] using
    realSineKernel_cartan_integral (oddSineParameter_pos n) F F' hF hF'

/-- The exact positive-root covariance integral has zero endpoint term
for every natural n, including n=0.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_root_integral
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) = 0 := by
  simpa only [oddSineParameter_sub_one, oddSineParameter_add_one, evenSineParameter_half_succ,
    Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast] using
    realSineKernel_root_integral (oddSineParameter_pos n) F F' hF hF'

/-- The compact rank-one kernel has strictly positive mass for every n.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_mass_pos (n : ℕ) :
    0 < ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n) := by
  have h : (-1 : ℝ) < ((2 * n : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast] using typeASineMoment_pos h

/-- The centered positive-odd-parameter rank-one integral has a strictly
positive real value on every compact weight of absolute value less than one.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem evenSineKernel_centeredWeight_integral
    (n : ℕ) (κ : ℝ) (hκ : |κ| < 1) :
    let z := ∫ t in (0 : ℝ)..Real.pi,
      ((Real.sin t ^ (2 * n) : ℝ) : ℂ) *
        Complex.exp (((κ * (t - Real.pi / 2) : ℝ) : ℂ) * Complex.I)
    0 < z.re ∧ z.im = 0 := by
  let F (t : ℝ) : ℂ :=
    ((Real.sin t ^ (2 * n) : ℝ) : ℂ) *
      Complex.exp (((κ * (t - Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  change 0 < (∫ t in (0 : ℝ)..Real.pi, F t).re ∧
    (∫ t in (0 : ℝ)..Real.pi, F t).im = 0
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hi := hF.intervalIntegrable (μ := volume) 0 Real.pi
  have hre (t : ℝ) : RCLike.re (F t) =
      Real.sin t ^ (2 * n) * Real.cos (κ * (t - Real.pi / 2)) := by
    change (F t).re = _
    simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have him (t : ℝ) : RCLike.im (F t) =
      Real.sin t ^ (2 * n) * Real.sin (κ * (t - Real.pi / 2)) := by
    change (F t).im = _
    simp only [F, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  constructor
  · change 0 < RCLike.re (∫ t in (0 : ℝ)..Real.pi, F t)
    rw [← intervalIntegral.intervalIntegral_re hi]
    simp only [hre]
    apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
    · intro t ht
      have ht' : |t - Real.pi / 2| ≤ Real.pi / 2 := abs_le.mpr
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hc : |κ * (t - Real.pi / 2)| < Real.pi / 2 := by
        rw [abs_mul]
        calc
          _ ≤ |κ| * (Real.pi / 2) := mul_le_mul_of_nonneg_left ht' (abs_nonneg κ)
          _ < 1 * (Real.pi / 2) := mul_lt_mul_of_pos_right hκ (half_pos Real.pi_pos)
          _ = _ := one_mul _
      rw [pow_mul]
      exact mul_nonneg (pow_nonneg (sq_nonneg _) n) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hc)).le
    · refine ⟨Real.pi / 2, ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩, ?_⟩
      simp
  · change RCLike.im (∫ t in (0 : ℝ)..Real.pi, F t) = 0
    rw [← intervalIntegral.intervalIntegral_im hi]
    simp only [him]
    let g (t : ℝ) := Real.sin t ^ (2 * n) * Real.sin (κ * (t - Real.pi / 2))
    have hg (t : ℝ) : g (Real.pi - t) = -g t := by
      dsimp only [g]
      rw [Real.sin_pi_sub,
        show κ * (Real.pi - t - Real.pi / 2) = -(κ * (t - Real.pi / 2)) by ring,
        Real.sin_neg, mul_neg]
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi) g Real.pi
    simp only [sub_self, sub_zero, hg, intervalIntegral.integral_neg] at he
    change (∫ t in (0 : ℝ)..Real.pi, g t) = 0
    linarith

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The original sine-kernel differential identities hold with values in
the finite-dimensional inducing representation space.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem evenSineKernel_cartan_and_root_integrals_vector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    (n : ℕ) (F F' : ℝ → V) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    ((∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
      ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
        (Real.sin (2 * t) : ℂ) • F' t)) =
      -((2 * n : ℕ) : ℂ) • ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) • F t) ∧
    ((∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
      ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
        (Real.sin t : ℂ) ^ 2 • F' t)) = 0) := by
  simpa only [oddSineParameter_sub_one, oddSineParameter_add_one, evenSineParameter_half_succ,
    Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast] using
    realSineKernel_cartan_and_root_integrals_vector (oddSineParameter_pos n) F F' hF hF'

end Langlands.RealCoveringGroups
