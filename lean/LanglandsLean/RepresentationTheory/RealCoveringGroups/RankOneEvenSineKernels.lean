import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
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
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  let A := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
    ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) * F t +
      (Real.sin (2 * t) : ℂ) * F' t)
  let B := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) * F t
  let D := fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
    (((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) + ((2 * n : ℕ) : ℂ)) * F t +
      (Real.sin (2 * t) : ℂ) * F' t)
  have hAc : Continuous A := by fun_prop
  have hBc : Continuous B := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hderiv (t : ℝ) : HasDerivAt
      (fun u : ℝ ↦ 2 * (Real.sin u : ℂ) ^ (2 * n + 1) * (Real.cos u : ℂ) * F u)
        (D t) t := hasDerivAt_evenSineKernel_cartan_primitive n F F' t (hF t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hDc.intervalIntegrable (0 : ℝ) Real.pi)
  have hend : (2 * (Real.sin Real.pi : ℂ) ^ (2 * n + 1) *
      (Real.cos Real.pi : ℂ) * F Real.pi) -
      (2 * (Real.sin 0 : ℂ) ^ (2 * n + 1) * (Real.cos 0 : ℂ) * F 0) = 0 := by simp
  rw [hend] at h
  have hD : D = fun t ↦ A t + ((2 * n : ℕ) : ℂ) * B t := by
    funext t
    dsimp only [D, A, B]
    ring
  rw [hD, intervalIntegral.integral_add
    (hAc.intervalIntegrable (0 : ℝ) Real.pi)
    ((hBc.intervalIntegrable (0 : ℝ) Real.pi).const_mul _),
    intervalIntegral.integral_const_mul] at h
  change (∫ t in (0 : ℝ)..Real.pi, A t) =
    -((2 * n : ℕ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, B t
  linear_combination h

/-- The exact positive-root covariance integral has zero endpoint term
for every natural n, including n=0.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_root_integral
    (n : ℕ) (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
      ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) = 0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  have hcont : Continuous (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * n) *
      ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_evenSineKernel_root_primitive n F F' t (hF t))
      (hcont.intervalIntegrable (0 : ℝ) Real.pi)
  simpa only [Real.sin_pi, Real.sin_zero, Complex.ofReal_zero,
    pow_succ, zero_mul, mul_zero, zero_sub, neg_zero] using h

/-- The compact rank-one kernel has strictly positive mass for every n.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_mass_pos (n : ℕ) :
    0 < ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n) := by
  apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
  · intro t _
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) n
  · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two, one_pow]
    exact zero_lt_one

end Langlands.RealCoveringGroups
