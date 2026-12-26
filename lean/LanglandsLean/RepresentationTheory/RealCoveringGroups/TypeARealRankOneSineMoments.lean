import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Real sine moments of the type A rank-one integral -/

noncomputable section

open Real Set MeasureTheory
open scoped Interval

namespace Langlands.RealCoveringGroups

/-- The sine power is integrable up to both endpoints for exponent greater than minus one.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem intervalIntegrable_typeASineMoment {s : ℝ} (hs : -1 < s) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sin t) ^ s) volume 0 π := by
  by_cases hp : 0 ≤ s
  · exact (continuous_sin.rpow_const (fun _ ↦ Or.inr hp)).intervalIntegrable _ _
  let a : ℝ := 2 / π
  have ha : 0 < a := div_pos (by norm_num) pi_pos
  have hpow := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π / 2) hs).const_mul (a ^ s)
  have hhalf : IntervalIntegrable (fun t : ℝ ↦ (Real.sin t) ^ s) volume 0 (π / 2) := by
    apply hpow.mono_fun'
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      apply continuous_sin.continuousOn.rpow_const
      intro t ht
      rw [uIoc_of_le (half_pos pi_pos).le] at ht
      exact Or.inl (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (half_lt_self pi_pos))).ne'
    · rw [uIoc_of_le (half_pos pi_pos).le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := ht.2.trans_lt (half_lt_self pi_pos)
      have hsin := sin_pos_of_pos_of_lt_pi ht.1 ht'
      rw [Real.norm_of_nonneg (rpow_nonneg hsin.le _), ← mul_rpow ha.le ht.1.le]
      exact rpow_le_rpow_of_nonpos (mul_pos ha ht.1) (mul_le_sin ht.1.le ht.2) (le_of_not_ge hp)
  have hreflect := hhalf.comp_sub_left π
  have he : (fun t : ℝ ↦ (Real.sin (π - t)) ^ s) = fun t : ℝ ↦ (Real.sin t) ^ s :=
    funext fun t ↦ by rw [sin_pi_sub]
  rw [he, sub_zero, show π - π / 2 = π / 2 by ring] at hreflect
  exact hhalf.trans hreflect.symm

/-- The zero-weight sine moment is strictly positive.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem typeASineMoment_pos {s : ℝ} (hs : -1 < s) :
    0 < ∫ t in (0 : ℝ)..π, (Real.sin t) ^ s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_typeASineMoment hs)
    (fun _ ht ↦ Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) s) pi_pos

private theorem hasDerivAt_typeASineCosine {ν : ℝ} (t : ℝ) (ht : t ∈ Ioo 0 π) :
    HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ ν * Real.cos x)
      (ν * (Real.sin t) ^ (ν - 1) - (ν + 1) * (Real.sin t) ^ (ν + 1)) t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h := ((Real.hasDerivAt_rpow_const (p := ν) (Or.inl hs.ne')).comp t (hasDerivAt_sin t)).mul
    (hasDerivAt_cos t)
  have hpow : (Real.sin t) ^ (ν + 1) = (Real.sin t) ^ (ν - 1) * (Real.sin t) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hs]
    congr 1
    ring
  have hp : (Real.sin t) ^ ν * Real.sin t = (Real.sin t) ^ (ν + 1) :=
    (Real.rpow_add_one hs.ne' ν).symm
  change HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ ν * Real.cos x)
    (ν * (Real.sin t) ^ (ν - 1) * Real.cos t * Real.cos t +
      (Real.sin t) ^ ν * (-Real.sin t)) t at h
  have hd : ν * (Real.sin t) ^ (ν - 1) * Real.cos t * Real.cos t +
      (Real.sin t) ^ ν * (-Real.sin t) =
      ν * (Real.sin t) ^ (ν - 1) - (ν + 1) * (Real.sin t) ^ (ν + 1) := by
    calc
      _ = ν * (Real.sin t) ^ (ν - 1) *
          ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) -
            (ν + 1) * (Real.sin t) ^ (ν + 1) := by
              rw [mul_neg, hp, hpow]
              ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rwa [hd] at h

/-- The complex-valued real sine kernel is integrable for a positive parameter.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem intervalIntegrable_realSineKernel {ν : ℝ} (hν : 0 < ν) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.sin t ^ (ν - 1) : ℝ) : ℂ)) volume 0 π := by
  have h := intervalIntegrable_typeASineMoment (s := ν - 1) (by linarith)
  exact ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩

/-- The Cartan covariance identity for every positive real rank-one parameter.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem realSineKernel_cartan_integral {ν : ℝ} (hν : 0 < ν)
    (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) *
      (((ν + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ) * F t + (Real.sin (2 * t) : ℂ) * F' t)) =
      -((ν - 1 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) * F t := by
  let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
  let A (t : ℝ) : ℂ :=
    w t * (((ν + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ) * F t + (Real.sin (2 * t) : ℂ) * F' t)
  let B (t : ℝ) : ℂ := w t * F t
  let H (t : ℝ) : ℂ := 2 * ((Real.sin t ^ ν * Real.cos t : ℝ) : ℂ) * F t
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hν
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  have hA : IntervalIntegrable A volume 0 π := hw.mul_continuousOn
    (show Continuous (fun t : ℝ ↦ ((ν + 1 : ℝ) : ℂ) * (Real.cos (2 * t) : ℂ) * F t +
      (Real.sin (2 * t) : ℂ) * F' t) by fun_prop).continuousOn
  have hB : IntervalIntegrable B volume 0 π := hw.mul_continuousOn hFc.continuousOn
  have hH : Continuous H := by
    have hpow : Continuous (fun t : ℝ ↦ Real.sin t ^ ν) :=
      continuous_sin.rpow_const (fun _ ↦ Or.inr hν.le)
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (hpow.mul continuous_cos))).mul hFc
  have hD (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt H (A t + ((ν - 1 : ℝ) : ℂ) * B t) t := by
    have hp := (((hasDerivAt_typeASineCosine t ht (ν := ν)).ofReal_comp).const_mul (2 : ℂ)).mul (hF t)
    apply hp.congr_deriv
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hpow₁ : Real.sin t ^ ν = Real.sin t ^ (ν - 1) * Real.sin t := by
      rw [← Real.rpow_add_one hs.ne']
      congr 1
      ring
    have hpow₂ : Real.sin t ^ (ν + 1) = Real.sin t ^ (ν - 1) * Real.sin t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hs]
      congr 1
      ring
    change 2 * ((ν * Real.sin t ^ (ν - 1) - (ν + 1) * Real.sin t ^ (ν + 1) : ℝ) : ℂ) * F t +
      2 * ((Real.sin t ^ ν * Real.cos t : ℝ) : ℂ) * F' t = A t + ((ν - 1 : ℝ) : ℂ) * B t
    simp only [A, B, w, hpow₁, hpow₂, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hH.continuousOn hD
    (hA.add (hB.const_mul _))
  rw [intervalIntegral.integral_add hA (hB.const_mul _), intervalIntegral.integral_const_mul] at h
  simp only [H, sin_pi, sin_zero, zero_rpow hν.ne', zero_mul, Complex.ofReal_zero, mul_zero,
    sub_self] at h
  change (∫ t in (0 : ℝ)..π, A t) = -((ν - 1 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..π, B t
  linear_combination h

/-- The positive-root covariance identity for every positive real rank-one parameter.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem realSineKernel_root_integral {ν : ℝ} (hν : 0 < ν)
    (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) *
      ((((ν + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ) * F t +
        (Real.sin t : ℂ) ^ 2 * F' t)) = 0 := by
  let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
  let A (t : ℝ) : ℂ :=
    w t * ((((ν + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ) * F t +
      (Real.sin t : ℂ) ^ 2 * F' t)
  let H (t : ℝ) : ℂ := ((Real.sin t ^ (ν + 1) : ℝ) : ℂ) * F t
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hν
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  have hA : IntervalIntegrable A volume 0 π := hw.mul_continuousOn
    (show Continuous (fun t : ℝ ↦ (((ν + 1) / 2 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ) * F t +
      (Real.sin t : ℂ) ^ 2 * F' t) by fun_prop).continuousOn
  have hν' : 0 < ν + 1 := by linarith
  have hH : Continuous H := (Complex.continuous_ofReal.comp
    (continuous_sin.rpow_const (fun _ ↦ Or.inr hν'.le))).mul hFc
  have hD (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt H (A t) t := by
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hp := ((Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hs.ne')).comp t (hasDerivAt_sin t))
    rw [add_sub_cancel_right] at hp
    apply (hp.ofReal_comp.mul (hF t)).congr_deriv
    have hpow₁ : Real.sin t ^ ν = Real.sin t ^ (ν - 1) * Real.sin t := by
      rw [← Real.rpow_add_one hs.ne']
      congr 1
      ring
    have hpow₂ : Real.sin t ^ (ν + 1) = Real.sin t ^ (ν - 1) * Real.sin t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hs]
      congr 1
      ring
    change ((((ν + 1) * Real.sin t ^ ν * Real.cos t : ℝ) : ℂ) * F t +
      ((Real.sin t ^ (ν + 1) : ℝ) : ℂ) * F' t) = A t
    simp only [A, w, Real.sin_two_mul, hpow₁, hpow₂]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hH.continuousOn hD hA
  simpa only [H, sin_pi, sin_zero, zero_rpow hν'.ne', Complex.ofReal_zero, zero_mul, sub_self] using h

end Langlands.RealCoveringGroups
