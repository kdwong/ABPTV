import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneVectorKernels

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

end Langlands.RealCoveringGroups
