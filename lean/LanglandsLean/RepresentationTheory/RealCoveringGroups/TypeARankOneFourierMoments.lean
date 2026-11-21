import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fourier coefficients of the real spherical rank-one integral -/

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators Interval

namespace Langlands.RealCoveringGroups

private def rotationCharacter (k t : ℝ) : ℂ :=
  Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)

/-- The Fourier coefficient of the real sine kernel at weight $k$.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
def realSineKernelFourierMoment (s k : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) * rotationCharacter k t

/-- Integration of the derivative of the rank-one primitive gives a
recurrence for all real rotation weights.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
theorem realSineKernelFourierMoment_recurrence {s : ℝ} (hs : 0 < s) (k : ℝ) :
    ((s + k : ℝ) : ℂ) * realSineKernelFourierMoment s (k + 1) +
      ((s - k : ℝ) : ℂ) * realSineKernelFourierMoment s (k - 1) = 0 := by
  let w (t : ℝ) : ℂ := (Real.sin t ^ (s - 1) : ℝ)
  let A (t : ℝ) : ℂ := ((s + k : ℝ) : ℂ) * (w t * rotationCharacter (k + 1) t)
  let B (t : ℝ) : ℂ := ((s - k : ℝ) : ℂ) * (w t * rotationCharacter (k - 1) t)
  let H (t : ℝ) : ℂ := 2 * ((Real.sin t ^ s : ℝ) : ℂ) * rotationCharacter k t
  have hw : IntervalIntegrable w volume 0 π := intervalIntegrable_realSineKernel hs
  have hEc (j : ℝ) : Continuous (rotationCharacter j) := by
    unfold rotationCharacter
    fun_prop
  have hA : IntervalIntegrable A volume 0 π :=
    (hw.mul_continuousOn (hEc (k + 1)).continuousOn).const_mul _
  have hB : IntervalIntegrable B volume 0 π :=
    (hw.mul_continuousOn (hEc (k - 1)).continuousOn).const_mul _
  have hH : Continuous H :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_sin.rpow_const (fun _ ↦ Or.inr hs.le)))).mul (hEc k)
  have hshift (t : ℝ) (u : ℝ) :
      rotationCharacter (k + u) t = rotationCharacter k t * rotationCharacter u t := by
    unfold rotationCharacter
    rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hsigned (t : ℝ) :
      rotationCharacter (-1) t = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    simpa only [rotationCharacter, neg_one_mul, one_mul, cos_neg, sin_neg, Complex.ofReal_neg, neg_mul,
      sub_eq_add_neg] using Complex.exp_ofReal_mul_I (-t)
  have hone (t : ℝ) :
      rotationCharacter 1 t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    simp [rotationCharacter, Complex.exp_ofReal_mul_I]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt H (A t + B t) t := by
    have hsin := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hp := (Real.hasDerivAt_rpow_const (p := s) (Or.inl hsin.ne')).comp t (hasDerivAt_sin t)
    have he := (((hasDerivAt_id t).const_mul k).ofReal_comp.mul_const Complex.I).cexp
    change HasDerivAt (rotationCharacter k)
      (rotationCharacter k t * (((k * 1 : ℝ) : ℂ) * Complex.I)) t at he
    apply ((hp.ofReal_comp.const_mul (2 : ℂ)).mul he).congr_deriv
    have hsPow : Real.sin t ^ s = Real.sin t ^ (s - 1) * Real.sin t := by
      rw [← Real.rpow_add_one hsin.ne', sub_add_cancel]
    change 2 * ((s * Real.sin t ^ (s - 1) * Real.cos t : ℝ) : ℂ) *
      rotationCharacter k t + 2 * ((Real.sin t ^ s : ℝ) : ℂ) *
        (rotationCharacter k t * (((k * 1 : ℝ) : ℂ) * Complex.I)) = A t + B t
    simp only [A, B, w, hsPow, hshift, sub_eq_add_neg k 1, hone, hsigned]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hH.continuousOn
    hder (hA.add hB)
  rw [intervalIntegral.integral_add hA hB] at h
  change (∫ t in (0 : ℝ)..π, A t) + (∫ t in (0 : ℝ)..π, B t) = _ at h
  simp only [A, B, H, sin_pi, sin_zero, zero_rpow hs.ne', Complex.ofReal_zero, mul_zero,
    zero_mul, sub_self, intervalIntegral.integral_const_mul] at h
  exact h

private theorem realSineKernelFourierMoment_step {s : ℝ} (hs : 0 < s) (a : ℕ) :
    let k : ℝ := 2 * (a : ℝ) + 1
    realSineKernelFourierMoment s (2 * ((a + 1 : ℕ) : ℝ)) =
        (((k - s) / (k + s) : ℝ) : ℂ) * realSineKernelFourierMoment s (2 * (a : ℝ)) ∧
      realSineKernelFourierMoment s (-(2 * ((a + 1 : ℕ) : ℝ))) =
        (((k - s) / (k + s) : ℝ) : ℂ) * realSineKernelFourierMoment s (-(2 * (a : ℝ))) := by
  intro k
  have hkp : 0 < k := by dsimp [k]; positivity
  have hne : ((k + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos hkp hs).ne'
  have h₁ : k + 1 = 2 * ((a + 1 : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
  have h₂ : k - 1 = 2 * (a : ℝ) := by dsimp [k]; ring
  have h₃ : -k + 1 = -(2 * (a : ℝ)) := by dsimp [k]; ring
  have h₄ : -k - 1 = -(2 * ((a + 1 : ℕ) : ℝ)) := by dsimp [k]; push_cast; ring
  have hp := realSineKernelFourierMoment_recurrence hs k
  rw [h₁, h₂] at hp
  have hm := realSineKernelFourierMoment_recurrence hs (-k)
  rw [h₃, h₄] at hm
  push_cast at hp hm ⊢
  push_cast at hne
  constructor
  · field_simp [hne]
    linear_combination hp
  · field_simp [hne]
    linear_combination hm

/-- The two even rotation weights have the same coefficient. Dividing
by the spherical coefficient gives the indicated finite product.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
theorem realSineKernelFourierMoment_even {s : ℝ} (hs : 0 < s) (a : ℕ) :
    let p : ℝ := ∏ j ∈ Finset.range a, (2 * (j : ℝ) + 1 - s) / (2 * (j : ℝ) + 1 + s)
    realSineKernelFourierMoment s (2 * (a : ℝ)) = (p : ℂ) * realSineKernelFourierMoment s 0 ∧
      realSineKernelFourierMoment s (-(2 * (a : ℝ))) = (p : ℂ) * realSineKernelFourierMoment s 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_range_succ]
    obtain ⟨hp, hm⟩ := realSineKernelFourierMoment_step hs a
    rw [hp, hm, ih.1, ih.2, Complex.ofReal_mul]
    constructor <;> ring

/-- The spherical coefficient of the sine kernel is the positive
integral of its real weight.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
theorem realSineKernelFourierMoment_zero {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ realSineKernelFourierMoment s 0 = (M : ℂ) := by
  refine ⟨∫ t in (0 : ℝ)..π, Real.sin t ^ (s - 1), typeASineMoment_pos (by linarith), ?_⟩
  simp [realSineKernelFourierMoment, rotationCharacter, intervalIntegral.integral_ofReal]

/-- At weight $2a$ or $-2a$, a coefficient is nonzero precisely when
none of the first $a$ positive odd integers equals the parameter.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
theorem realSineKernelFourierMoment_even_ne_zero_iff {s : ℝ} (hs : 0 < s) (a : ℕ) :
    (realSineKernelFourierMoment s (2 * (a : ℝ)) ≠ 0 ↔
      ∀ j : ℕ, j < a → s ≠ 2 * (j : ℝ) + 1) ∧
    (realSineKernelFourierMoment s (-(2 * (a : ℝ))) ≠ 0 ↔
      ∀ j : ℕ, j < a → s ≠ 2 * (j : ℝ) + 1) := by
  obtain ⟨M, hM, h0⟩ := realSineKernelFourierMoment_zero hs
  obtain ⟨hp, hm⟩ := realSineKernelFourierMoment_even hs a
  rw [hp, hm, h0]
  have hn (j : ℕ) : 2 * (j : ℝ) + 1 + s ≠ 0 := by positivity
  have hprod :
      (∏ j ∈ Finset.range a, (2 * (j : ℝ) + 1 - s) / (2 * (j : ℝ) + 1 + s)) ≠ 0 ↔
        ∀ j : ℕ, j < a → s ≠ 2 * (j : ℝ) + 1 := by
    rw [Finset.prod_ne_zero_iff]
    simp only [Finset.mem_range]
    constructor
    · intro h j hj he
      apply h j hj
      rw [he, sub_self, zero_div]
    · intro h j hj
      exact div_ne_zero (sub_ne_zero.mpr (h j hj).symm) (hn j)
  have hmul (p : ℝ) : ((p : ℂ) * (M : ℂ) ≠ 0) ↔ p ≠ 0 := by
    constructor
    · intro h hp₀
      exact h (by simp [hp₀])
    · intro h
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h) (Complex.ofReal_ne_zero.mpr (ne_of_gt hM))
  exact ⟨(hmul _).trans hprod, (hmul _).trans hprod⟩

/-- In the open rank-one complementary interval, every normalized
even Fourier coefficient is positive.

Blueprint: unitary_shimura.type_a_rank_one_fourier_moments
-/
theorem exists_pos_realSineKernelFourierMoment_even_normalized
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (a : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      realSineKernelFourierMoment s (2 * (a : ℝ)) / realSineKernelFourierMoment s 0 = (c : ℂ) ∧
      realSineKernelFourierMoment s (-(2 * (a : ℝ))) / realSineKernelFourierMoment s 0 = (c : ℂ) := by
  obtain ⟨M, hM, h0⟩ := realSineKernelFourierMoment_zero hs
  have hne : realSineKernelFourierMoment s 0 ≠ 0 := h0 ▸ Complex.ofReal_ne_zero.mpr hM.ne'
  obtain ⟨hp, hm⟩ := realSineKernelFourierMoment_even hs a
  refine ⟨∏ j ∈ Finset.range a, (2 * (j : ℝ) + 1 - s) / (2 * (j : ℝ) + 1 + s),
    Finset.prod_pos fun j _ ↦ ?_, ?_, ?_⟩
  · exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  · rw [hp, mul_div_cancel_right₀ _ hne]
  · rw [hm, mul_div_cancel_right₀ _ hne]

end Langlands.RealCoveringGroups
