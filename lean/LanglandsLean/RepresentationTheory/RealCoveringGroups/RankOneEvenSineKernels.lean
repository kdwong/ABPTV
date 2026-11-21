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
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
  let A (t : ℝ) := (Real.sin t : ℂ) ^ (2 * n) •
    ((((2 * n + 2 : ℕ) : ℂ) * (Real.cos (2 * t) : ℂ)) • F t +
      (Real.sin (2 * t) : ℂ) • F' t)
  let B (t : ℝ) := (Real.sin t : ℂ) ^ (2 * n) • F t
  let E (t : ℝ) := (Real.sin t : ℂ) ^ (2 * n) •
    ((((n + 1 : ℕ) : ℂ) * (Real.sin (2 * t) : ℂ)) • F t +
      (Real.sin t : ℂ) ^ 2 • F' t)
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hE : Continuous E := by dsimp only [E]; fun_prop
  let b := Module.finBasis ℂ V
  have hL (l : V →L[ℂ] ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ l (F s)) (l (F' t)) t :=
    (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hF t)
  have hℓ (l : V →L[ℂ] ℂ) : Continuous (fun t : ℝ ↦ l (F' t)) :=
    l.continuous.comp hF'
  constructor
  · apply b.repr.injective
    ext j
    let l : V →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
    change l (∫ t in (0 : ℝ)..Real.pi, A t) =
      l (-((2 * n : ℕ) : ℂ) • ∫ t in (0 : ℝ)..Real.pi, B t)
    rw [map_smul, ← l.intervalIntegral_comp_comm (hA.intervalIntegrable 0 Real.pi),
      ← l.intervalIntegral_comp_comm (hB.intervalIntegrable 0 Real.pi)]
    simp only [A, B, map_smul, map_add, smul_eq_mul]
    exact evenSineKernel_cartan_integral n _ _ (hL l) (hℓ l)
  · apply b.repr.injective
    ext j
    let l : V →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
    change l (∫ t in (0 : ℝ)..Real.pi, E t) = l 0
    rw [map_zero, ← l.intervalIntegral_comp_comm (hE.intervalIntegrable 0 Real.pi)]
    simp only [E, map_smul, map_add, smul_eq_mul]
    exact evenSineKernel_root_integral n _ _ (hL l) (hℓ l)

end Langlands.RealCoveringGroups
