import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicity

/-! # The normalized rank-one integral on the Cartan -/

noncomputable section
open LieAlgebra Representation MeasureTheory
namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 600000 in
/-- On the zero and opposite weight-two terms of the original Cartan
orbit, the normalized integral is the normalized reflection factor. -/
theorem spherical_rankOneIntegral_three_rotation_terms
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : ℝ → K) (ρ : Representation ℂ K V)
    (f f₀ fp fm : V →ₗ[ℂ] ℂ)
    (horbit : ∀ t v, f (ρ (r t) v) = f₀ v +
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * fp v +
      Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) * fm v)
    {s : ℝ} (hs : 0 < s) (v : V) :
    rankOneMultiplicityIntegral r ρ (Representation.trivial ℂ K ℂ) 0 s f v =
      f₀ v + ((1 - (s : ℂ)) / (1 + (s : ℂ))) * (fp v + fm v) := by
  let w (t : ℝ) : ℂ := ((Real.sin t ^ (s - 1) : ℝ) : ℂ)
  have hi (k : ℝ) (z : ℂ) : IntervalIntegrable
      (fun t : ℝ ↦ w t * (Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) * z))
      volume 0 Real.pi :=
    (intervalIntegrable_realSineKernel hs).mul_continuousOn
      (show Continuous (fun t : ℝ ↦
        Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) * z) by fun_prop).continuousOn
  have hi₀ : IntervalIntegrable (fun t : ℝ ↦ w t * f₀ v) volume 0 Real.pi := by
    simpa only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      using hi 0 (f₀ v)
  have hmoment (k : ℝ) (z : ℂ) :
      (∫ t in (0 : ℝ)..Real.pi,
        w t * (Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) * z)) =
      realSineKernelFourierMoment s k * z := by
    calc
      _ = (∫ t in (0 : ℝ)..Real.pi,
          w t * Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) * z := by
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_congr
        intro t _
        exact (mul_assoc _ _ _).symm
      _ = _ := rfl
  have hmoment₀ : (∫ t in (0 : ℝ)..Real.pi, w t * f₀ v) =
      realSineKernelFourierMoment s 0 * f₀ v := by
    simpa only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      using hmoment 0 (f₀ v)
  have hp : realSineKernelFourierMoment s 2 =
      ((1 - (s : ℂ)) / (1 + (s : ℂ))) * realSineKernelFourierMoment s 0 := by
    simpa [rankOneScalarProduct] using
      realSineKernelFourierMoment_outward hs (k := 0) (by norm_num) 1
  have hm : realSineKernelFourierMoment s (-2) =
      ((1 - (s : ℂ)) / (1 + (s : ℂ))) * realSineKernelFourierMoment s 0 := by
    simpa [rankOneScalarProduct] using
      realSineKernelFourierMoment_negative_outward hs (k := 0) (by norm_num) 1
  have hden := realSineKernelFourierMoment_ne_zero hs (k := 0) (by norm_num)
  unfold rankOneMultiplicityIntegral
  simp only [Representation.trivial_apply]
  change (centeredSineKernelMoment s 0)⁻¹ *
    (∫ t in (0 : ℝ)..Real.pi, w t * f (ρ (r t) v)) = _
  simp_rw [horbit, mul_add]
  rw [intervalIntegral.integral_add (hi₀.add (hi 2 (fp v))) (hi (-2) (fm v)),
    intervalIntegral.integral_add hi₀ (hi 2 (fp v)), hmoment₀, hmoment, hmoment, hp, hm,
    centeredSineKernelMoment_eq]
  simp only [neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  calc
    _ = ((realSineKernelFourierMoment s 0)⁻¹ * realSineKernelFourierMoment s 0) *
        (f₀ v + ((1 - (s : ℂ)) / (1 + (s : ℂ))) * (fp v + fm v)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hden, one_mul]; ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The original spherical compact multiplicity integral gives
`(f+s*g)/(1+s)` when `g` is the reflected Cartan functional. -/
theorem original_cartan_rankOne_factor_of_rotation_integral
    {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    (ρ : Representation ℂ K L)
    (hbracket : ∀ k x y, ρ k ⁅x,y⁆ = ⁅ρ k x, ρ k y⁆)
    (C : Subgroup K) (r : ℝ → K) (hzero : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (Q : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (ρ.comp C.subtype) (Representation.trivial ℂ C ℂ)))
    (hQ : IsNormalizedRankOneMultiplicityFamily C r ρ
      (Representation.trivial ℂ K ℂ) 0 Q)
    (H₀ H₁ Y : L)
    (horbit : ∀ t : ℝ, ρ (r (-t)) (H₀ + H₁) = H₀ +
      (Real.cos (2 * t) : ℂ) • H₁ + (Real.sin (2 * t) : ℂ) • Y)
    (f g : Representation.IntertwiningMap (ρ.comp C.subtype) (Representation.trivial ℂ C ℂ))
    (hf : ∀ X, f X = killingForm ℂ L (H₀ + H₁) X)
    (hg : ∀ X, g X = killingForm ℂ L (H₀ - H₁) X)
    {s : ℝ} (hs : 0 < s) :
    Q (s : ℂ) f = (1 + (s : ℂ))⁻¹ • (f + (s : ℂ) • g) := by
  let b := killingForm ℂ L
  let f₀ : L →ₗ[ℂ] ℂ := b H₀
  let fp : L →ₗ[ℂ] ℂ := (2⁻¹ : ℂ) • b H₁ - (Complex.I / 2) • b Y
  let fm : L →ₗ[ℂ] ℂ := (2⁻¹ : ℂ) • b H₁ + (Complex.I / 2) • b Y
  have hrot (t : ℝ) (X : L) : f (ρ (r t) X) = f₀ X +
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * fp X +
      Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) * fm X := by
    have hinv (Z : L) : ρ (r t) (ρ (r (-t)) Z) = Z := by
      change (ρ (r t) * ρ (r (-t))) Z = Z
      rw [← map_mul, ← hadd, add_neg_cancel, hzero, map_one]
      rfl
    have h := killingForm_representation_apply K ρ hbracket (r t)
      (ρ (r (-t)) (H₀ + H₁)) X
    rw [hinv, horbit] at h
    have hxp := Complex.exp_ofReal_mul_I (2 * t)
    have hxm : Complex.exp (((-2 * t : ℝ) : ℂ) * Complex.I) =
        (Real.cos (2 * t) : ℂ) - (Real.sin (2 * t) : ℂ) * Complex.I := by
      rw [Complex.exp_ofReal_mul_I, show -2 * t = -(2 * t) by ring,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hf, h, hxp, hxm]
    simp only [b, f₀, fp, fm, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  have hden : 1 + (s : ℂ) ≠ 0 := by
    have hr : (1 : ℝ) + s ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast hr
  ext X
  change (Q (s : ℂ) f) X = (1 + (s : ℂ))⁻¹ * (f X + (s : ℂ) * g X)
  calc
    _ = rankOneMultiplicityIntegral r ρ (Representation.trivial ℂ K ℂ) 0 s f.toLinearMap X :=
      hQ.2 s hs f X
    _ = f₀ X + ((1 - (s : ℂ)) / (1 + (s : ℂ))) * (fp X + fm X) :=
      spherical_rankOneIntegral_three_rotation_terms r ρ f.toLinearMap f₀ fp fm hrot hs X
    _ = _ := by
      rw [hf, hg]
      simp only [b, f₀, fp, fm, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, map_add, map_sub, smul_eq_mul]
      field_simp [hden]
      ring

end Langlands.RealCoveringGroups
