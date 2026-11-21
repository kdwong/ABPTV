import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARankOneFourierMoments
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarProducts
import Mathlib.Tactic

/-!
# Fourier integrals for every pseudospherical rank-one weight

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The Fourier moment is the existing integral `realSineKernelFourierMoment`.
The centered moment below is defined by its integral. Its comparison with
the uncentered moment is proved, including the quarter-rotation phase.
-/

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators Interval

namespace Langlands.RealCoveringGroups

/-- The centered Fourier integral of the compact rank-one sine kernel.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def centeredSineKernelMoment (s k : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
    Complex.exp (((k * (t - π / 2) : ℝ) : ℂ) * Complex.I)

theorem centeredSineKernelMoment_eq (s k : ℝ) :
    centeredSineKernelMoment s k =
      Complex.exp (((-k * (π / 2) : ℝ) : ℂ) * Complex.I) *
        realSineKernelFourierMoment s k := by
  unfold centeredSineKernelMoment realSineKernelFourierMoment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  change _ = Complex.exp (((-k * (π / 2) : ℝ) : ℂ) * Complex.I) *
    (((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
      Complex.exp (((k * t : ℝ) : ℂ) * Complex.I))
  rw [show k * (t - π / 2) = -k * (π / 2) + k * t by ring,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Reflection about the middle of the integration interval reverses the weight.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem centeredSineKernelMoment_neg (s k : ℝ) :
    centeredSineKernelMoment s (-k) = centeredSineKernelMoment s k := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
      Complex.exp (((k * (t - π / 2) : ℝ) : ℂ) * Complex.I)) π
    (a := (0 : ℝ)) (b := π)
  rw [sub_self, sub_zero] at h
  unfold centeredSineKernelMoment
  convert h using 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [sin_pi_sub]
  congr 3
  ring

/-- The centered normalizing integral has strictly positive real part on the minimal weights.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem centeredSineKernelMoment_re_pos {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : |k| < 1) : 0 < (centeredSineKernelMoment s k).re := by
  let f (t : ℝ) : ℂ := ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
    Complex.exp (((k * (t - π / 2) : ℝ) : ℂ) * Complex.I)
  have hi : IntervalIntegrable f volume 0 π :=
    (intervalIntegrable_realSineKernel hs).mul_continuousOn
      (show Continuous (fun t : ℝ ↦
        Complex.exp (((k * (t - π / 2) : ℝ) : ℂ) * Complex.I)) by fun_prop).continuousOn
  have hre (t : ℝ) : RCLike.re (f t) =
      Real.sin t ^ (s - 1) * Real.cos (k * (t - π / 2)) := by
    change (f t).re = _
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  change 0 < RCLike.re (∫ t in (0 : ℝ)..π, f t)
  rw [← intervalIntegral.intervalIntegral_re hi]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ⟨Complex.reCLM.integrable_comp hi.1, Complex.reCLM.integrable_comp hi.2⟩ _ pi_pos
  intro t ht
  change 0 < RCLike.re (f t)
  rw [hre]
  have hb : |t - π / 2| ≤ π / 2 := abs_le.mpr
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hkt : |k * (t - π / 2)| < π / 2 := by
    rw [abs_mul]
    calc
      _ ≤ |k| * (π / 2) := mul_le_mul_of_nonneg_left hb (abs_nonneg k)
      _ < 1 * (π / 2) := mul_lt_mul_of_pos_right hk (half_pos pi_pos)
      _ = _ := one_mul _
  exact mul_pos (Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) _)
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hkt))

theorem centeredSineKernelMoment_ne_zero {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : |k| < 1) : centeredSineKernelMoment s k ≠ 0 := by
  intro h
  have hp := centeredSineKernelMoment_re_pos hs hk
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl (0 : ℝ)) hp

theorem realSineKernelFourierMoment_ne_zero {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : |k| < 1) : realSineKernelFourierMoment s k ≠ 0 := by
  intro h
  apply centeredSineKernelMoment_ne_zero hs hk
  rw [centeredSineKernelMoment_eq, h, mul_zero]

/-- The actual Fourier integrals have the normalized finite-product ratio.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem realSineKernelFourierMoment_outward {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : -1 < k) (n : ℕ) :
    realSineKernelFourierMoment s (k + 2 * (n : ℝ)) =
      rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) n *
        realSineKernelFourierMoment s k := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := realSineKernelFourierMoment_recurrence hs (k + 2 * (n : ℝ) + 1)
      have hplus : k + 2 * (n : ℝ) + 1 + 1 = k + 2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hminus : k + 2 * (n : ℝ) + 1 - 1 = k + 2 * (n : ℝ) := by ring
      rw [hplus, hminus, ih] at h
      have hden : ((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) + (s : ℂ) ≠ 0 :=
        rankOneScalarProduct_denominator_ne_zero (by linarith) hs.le n
      have hsucc := rankOneScalarProduct_succ ((1 + k : ℝ) : ℂ) (s : ℂ) n
      have hcancel : rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) (n + 1) *
          (((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) + (s : ℂ)) =
          rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) n *
            (((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) - (s : ℂ)) := by
        rw [hsucc, div_mul_cancel₀ _ hden]
      apply mul_right_cancel₀ hden
      rw [mul_right_comm _ (realSineKernelFourierMoment s k), hcancel]
      push_cast at h ⊢
      linear_combination h

/-- The normalized integral on every outward compact weight, including the minimal weight.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem realSineKernelFourierMoment_normalized {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : |k| < 1) (n : ℕ) :
    realSineKernelFourierMoment s (k + 2 * (n : ℝ)) /
        realSineKernelFourierMoment s k =
      rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) n := by
  rw [realSineKernelFourierMoment_outward hs (by linarith [(abs_lt.mp hk).1]) n,
    mul_div_cancel_right₀ _ (realSineKernelFourierMoment_ne_zero hs hk)]

/-- The negative weight string has the same normalized product as its positive opposite.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem realSineKernelFourierMoment_negative_outward {s : ℝ} (hs : 0 < s)
    {k : ℝ} (hk : -1 < k) (n : ℕ) :
    realSineKernelFourierMoment s (-(k + 2 * (n : ℝ))) =
      rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) n *
        realSineKernelFourierMoment s (-k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := realSineKernelFourierMoment_recurrence hs (-(k + 2 * (n : ℝ) + 1))
      have hplus : -(k + 2 * (n : ℝ) + 1) + 1 = -(k + 2 * (n : ℝ)) := by ring
      have hminus : -(k + 2 * (n : ℝ) + 1) - 1 =
          -(k + 2 * ((n + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hplus, hminus, ih] at h
      have hden : ((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) + (s : ℂ) ≠ 0 :=
        rankOneScalarProduct_denominator_ne_zero (by linarith) hs.le n
      have hsucc := rankOneScalarProduct_succ ((1 + k : ℝ) : ℂ) (s : ℂ) n
      have hcancel : rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) (n + 1) *
          (((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) + (s : ℂ)) =
          rankOneScalarProduct ((1 + k : ℝ) : ℂ) (s : ℂ) n *
            (((1 + k : ℝ) : ℂ) + 2 * (n : ℂ) - (s : ℂ)) := by
        rw [hsucc, div_mul_cancel₀ _ hden]
      apply mul_right_cancel₀ hden
      rw [mul_right_comm _ (realSineKernelFourierMoment s (-k)), hcancel]
      push_cast at h ⊢
      linear_combination h

/-- Equations (13.15)(a), (b), and (c) follow from one integral calculation.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOne_fourier_three_families {s : ℝ} (hs : 0 < s) (n : ℕ) :
    realSineKernelFourierMoment s (2 * (n : ℝ)) /
        realSineKernelFourierMoment s 0 = rankOneScalarProduct 1 (s : ℂ) n ∧
    realSineKernelFourierMoment s (1 / 2 + 2 * (n : ℝ)) /
        realSineKernelFourierMoment s (1 / 2) =
      rankOneScalarProduct (3 / 2) (s : ℂ) n ∧
    realSineKernelFourierMoment s (3 / 2 + 2 * (n : ℝ)) /
        realSineKernelFourierMoment s (-(1 / 2)) =
      rankOneScalarProduct (1 / 2) (s : ℂ) (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using realSineKernelFourierMoment_normalized hs (k := 0) (by norm_num) n
  · have h := realSineKernelFourierMoment_normalized hs (k := 1 / 2) (by norm_num) n
    norm_num at h ⊢
    exact h
  · have h := realSineKernelFourierMoment_normalized hs (k := -(1 / 2)) (by norm_num) (n + 1)
    rw [show -(1 / 2 : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) =
      3 / 2 + 2 * (n : ℝ) by push_cast; ring] at h
    norm_num at h ⊢
    exact h

end Langlands.RealCoveringGroups
