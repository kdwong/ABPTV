import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

/-- The sine moments satisfy the recurrence given by the rank-one differential identity.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem typeASineMoment_recurrence {ν : ℝ} (hν : 0 < ν) :
    (ν + 1) * (∫ t in (0 : ℝ)..π, (Real.sin t) ^ (ν + 1)) =
      ν * (∫ t in (0 : ℝ)..π, (Real.sin t) ^ (ν - 1)) := by
  have h₀ := intervalIntegrable_typeASineMoment (s := ν - 1) (by linarith)
  have h₂ := intervalIntegrable_typeASineMoment (s := ν + 1) (by linarith)
  have hcont : Continuous (fun t : ℝ ↦ (Real.sin t) ^ ν * Real.cos t) :=
    (continuous_sin.rpow_const (fun _ ↦ Or.inr hν.le)).mul continuous_cos
  have hder (t : ℝ) (ht : t ∈ Ioo 0 π) := hasDerivAt_typeASineCosine t ht (ν := ν)
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hcont.continuousOn hder
    ((h₀.const_mul ν).sub (h₂.const_mul (ν + 1)))
  rw [intervalIntegral.integral_sub (h₀.const_mul ν) (h₂.const_mul (ν + 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hz
  simp only [sin_pi, sin_zero, zero_rpow hν.ne', zero_mul, sub_self] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The weight-two cosine coefficient for every positive real rank-one parameter.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem typeASineMoment_two {ν : ℝ} (hν : 0 < ν) :
    (∫ t in (0 : ℝ)..π, (Real.sin t) ^ (ν - 1) * Real.cos (2 * t)) =
      (1 - ν) / (1 + ν) * (∫ t in (0 : ℝ)..π, (Real.sin t) ^ (ν - 1)) := by
  have h₀ := intervalIntegrable_typeASineMoment (s := ν - 1) (by linarith)
  have h₂ := intervalIntegrable_typeASineMoment (s := ν + 1) (by linarith)
  have he : EqOn (fun t : ℝ ↦ (Real.sin t) ^ (ν - 1) * Real.cos (2 * t))
      (fun t : ℝ ↦ (Real.sin t) ^ (ν - 1) - 2 * (Real.sin t) ^ (ν + 1)) [[0, π]] := by
    intro t ht
    rw [uIcc_of_le pi_pos.le] at ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hp : (Real.sin t) ^ (ν + 1) = (Real.sin t) ^ (ν - 1) * (Real.sin t) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add' hs (by linarith : ν - 1 + 2 ≠ 0)]
      congr 1
      ring
    change (Real.sin t) ^ (ν - 1) * Real.cos (2 * t) =
      (Real.sin t) ^ (ν - 1) - 2 * (Real.sin t) ^ (ν + 1)
    rw [Real.cos_two_mul_eq_one_sub, hp]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_sub h₀ (h₂.const_mul 2),
    intervalIntegral.integral_const_mul]
  have hr := typeASineMoment_recurrence hν
  have hn : 1 + ν ≠ 0 := by linarith
  field_simp [hn]
  linarith

/-- The two spherical level-two rotation weights have the same scalar
for every positive real parameter.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem realSineKernel_weight_two_integrals {ν k : ℝ} (hν : 0 < ν) (hk : k = 2 ∨ k = -2) :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) *
      Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) =
      (((1 - ν) / (1 + ν) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) := by
  let w (t : ℝ) : ℝ := Real.sin t ^ (ν - 1)
  let C (t : ℝ) : ℝ := w t * Real.cos (2 * t)
  let S (t : ℝ) : ℝ := w t * Real.sin (2 * t)
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_typeASineMoment (by linarith)
  have hC : IntervalIntegrable C volume 0 π := hw.mul_continuousOn
    (show Continuous (fun t : ℝ ↦ Real.cos (2 * t)) by fun_prop).continuousOn
  have hS : IntervalIntegrable S volume 0 π := hw.mul_continuousOn
    (show Continuous (fun t : ℝ ↦ Real.sin (2 * t)) by fun_prop).continuousOn
  have hCℂ : IntervalIntegrable (fun t ↦ (C t : ℂ)) volume 0 π :=
    ⟨Complex.ofRealCLM.integrable_comp hC.1, Complex.ofRealCLM.integrable_comp hC.2⟩
  have hSℂ : IntervalIntegrable (fun t ↦ (S t : ℂ)) volume 0 π :=
    ⟨Complex.ofRealCLM.integrable_comp hS.1, Complex.ofRealCLM.integrable_comp hS.2⟩
  have hanti (t : ℝ) : S (π - t) = -S t := by
    simp only [S, w, sin_pi_sub, sin_two_mul, cos_pi_sub]
    ring
  have hzero : (∫ t in (0 : ℝ)..π, S t) = 0 := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π) S π
    simp only [hanti, intervalIntegral.integral_neg, sub_zero, sub_self] at h
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ t : ℝ,
      (w t : ℂ) * Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) =
        (C t : ℂ) + a * (S t : ℂ) := by
    rcases hk with rfl | rfl
    · refine ⟨Complex.I, fun t ↦ ?_⟩
      rw [Complex.exp_ofReal_mul_I]
      simp only [C, S, Complex.ofReal_mul]
      ring
    · refine ⟨-Complex.I, fun t ↦ ?_⟩
      rw [Complex.exp_ofReal_mul_I, neg_mul, cos_neg, sin_neg, Complex.ofReal_neg]
      simp only [C, S, Complex.ofReal_mul]
      ring
  change (∫ t in (0 : ℝ)..π, (w t : ℂ) * Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) = _
  simp_rw [ha]
  rw [intervalIntegral.integral_add hCℂ (hSℂ.const_mul a), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hzero, Complex.ofReal_zero,
    mul_zero, add_zero, intervalIntegral.integral_ofReal]
  exact_mod_cast typeASineMoment_two hν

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

/-- On the rotation weights zero and ±two the normalized sine integral is
the stated rational combination of the values at zero and the quarter-turn.

Blueprint: unitary_shimura.type_a_real_sine_moments
-/
theorem realSineKernel_normalized_integral_of_levelTwo {ν : ℝ} (hν : 0 < ν)
    (F : ℝ → ℂ) (a b c : ℂ)
    (hF : ∀ t : ℝ, F t = a + Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * b +
      Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) * c) :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ))⁻¹ *
        (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ) * F t) =
      (F 0 + (ν : ℂ) * F (π / 2)) / (1 + (ν : ℂ)) := by
  let w (t : ℝ) : ℂ := (Real.sin t ^ (ν - 1) : ℝ)
  let M := ∫ t in (0 : ℝ)..π, w t
  have hM : M ≠ 0 := by
    change (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (ν - 1) : ℝ) : ℂ)) ≠ 0
    rw [intervalIntegral.integral_ofReal]
    exact Complex.ofReal_ne_zero.mpr (typeASineMoment_pos (s := ν - 1) (by linarith)).ne'
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hν
  have hint (k : ℝ) (z : ℂ) :
      IntervalIntegrable (fun t : ℝ ↦ w t * Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) * z)
        volume 0 π := by
    apply IntervalIntegrable.mul_const
    exact hw.mul_continuousOn (show Continuous (fun t : ℝ ↦
      Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) by fun_prop).continuousOn
  have hsplit (t : ℝ) : w t * F t =
      w t * a + w t * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * b +
        w t * Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) * c := by
    rw [hF]
    ring
  have hI : (∫ t in (0 : ℝ)..π, w t * F t) =
      M * a + (((1 - ν) / (1 + ν) : ℝ) : ℂ) * M * b +
        (((1 - ν) / (1 + ν) : ℝ) : ℂ) * M * c := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add ((hw.mul_const a).add (hint 2 b)) (hint (-2) c),
      intervalIntegral.integral_add (hw.mul_const a) (hint 2 b)]
    simp only [intervalIntegral.integral_mul_const]
    rw [show (∫ t in (0 : ℝ)..π, w t * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) =
      (((1 - ν) / (1 + ν) : ℝ) : ℂ) * M from realSineKernel_weight_two_integrals hν (Or.inl rfl),
      show (∫ t in (0 : ℝ)..π, w t * Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I)) =
      (((1 - ν) / (1 + ν) : ℝ) : ℂ) * M from realSineKernel_weight_two_integrals hν (Or.inr rfl)]
  have hzero : F 0 = a + b + c := by rw [hF]; simp
  have hhalf : F (π / 2) = a - b - c := by
    rw [hF, show 2 * (π / 2) = π by ring, show -2 * (π / 2) = -π by ring,
      Complex.exp_pi_mul_I, Complex.ofReal_neg, neg_mul (↑π : ℂ) Complex.I,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [sub_eq_add_neg]
  change M⁻¹ * (∫ t in (0 : ℝ)..π, w t * F t) = _
  rw [hI, hzero, hhalf]
  have hden : 1 + (ν : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + ν ≠ 0 by linarith)
  push_cast
  field_simp [hM, hden]
  <;> ring

end Langlands.RealCoveringGroups
