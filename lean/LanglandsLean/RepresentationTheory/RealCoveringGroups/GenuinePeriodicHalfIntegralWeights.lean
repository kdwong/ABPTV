import Mathlib.Algebra.Order.Ring.Abs
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.Tactic

/-! Half-integral weights for genuine compact rotations. -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {L H K V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- If the two-pi rotation acts by minus one, every integral doubled weight is odd. -/
theorem odd_doubled_weight_of_genuine_rotation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hg : ρ (γ (2 * Real.pi)) = -1) (m : ℤ)
    (he : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue ((m : ℂ) / 2)) :
    Odd m := by
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hAv := hv.apply_eq_smul
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  have hDv : D v = (-(m : ℂ) / 2 * Complex.I) • v := by
    have h := congrArg (fun x : V ↦ -Complex.I • x) hAv
    change -Complex.I • (Complex.I • D v) = _ at h
    rw [smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
    simpa only [neg_div, neg_mul, mul_comm Complex.I] using h
  apply Int.not_even_iff_odd.mp
  rintro ⟨a, ha⟩
  have h := oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v _ hDv
    (2 * Real.pi)
  have hexp : (-(m : ℂ) / 2 * Complex.I) * (↑(2 * Real.pi) : ℂ) =
      (-a : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    rw [ha]
    push_cast
    ring
  rw [hg, LinearMap.neg_apply, Module.End.one_apply, hexp,
    Complex.exp_int_mul_two_pi_mul_I, one_smul] at h
  exact (show (-1 : ℂ) ≠ 1 by norm_num)
    (smul_left_injective ℂ hv.2 (by simpa only [neg_one_smul, one_smul] using h))

/-- A genuine four-pi periodic rotation has odd half-integral spectrum. -/
theorem genuine_four_pi_period_imaginary_eigenvalue
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1) (hg : ρ (γ (2 * Real.pi)) = -1)
    (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) :
    ∃ m : ℤ, Odd m ∧ z = (m : ℂ) / 2 := by
  obtain ⟨m, hm⟩ := four_pi_period_imaginary_eigenvalue hV ρ hρ γ hs h0 hmul hperiod z hz
  refine ⟨m, odd_doubled_weight_of_genuine_rotation hV ρ hρ γ hs h0 hmul hg m ?_, hm⟩
  rwa [← hm]

/-- An odd integral weight with half-norm at most two has absolute value one or three. -/
theorem odd_int_half_norm_cases (m : ℤ) (hm : Odd m) (h : ‖(m : ℂ) / 2‖ ≤ 2) :
    |m| = 1 ∨ |m| = 3 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat] at h
  have hb : |m| ≤ 4 := by exact_mod_cast (show |(m : ℝ)| ≤ 4 by linarith)
  have ho := Int.odd_iff.mp (odd_abs.mpr hm)
  have hn := abs_nonneg m
  omega

/-- For a genuine four-pi periodic rotation, a spectral bound of two improves to three halves. -/
theorem genuine_rotation_spectral_bound_three_halves
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1) (hg : ρ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 3 / 2 := by
  intro z hz
  obtain ⟨m, hm, he⟩ := genuine_four_pi_period_imaginary_eigenvalue hV ρ hρ
    γ hs h0 hmul hperiod hg z hz
  have hc := odd_int_half_norm_cases m hm (he ▸ hlevel z hz)
  have hr : |(m : ℝ)| ≤ 3 := by
    exact_mod_cast (show |m| ≤ 3 by rcases hc with h | h <;> omega)
  rw [he, norm_div, Complex.norm_intCast, Complex.norm_ofNat]
  linarith

/-- For a genuine four-pi periodic rotation, a spectral bound of one improves to one half. -/
theorem genuine_rotation_spectral_bound_half
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1) (hg : ρ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2 := by
  intro z hz
  obtain ⟨m, hm, he⟩ := genuine_four_pi_period_imaginary_eigenvalue hV ρ hρ
    γ hs h0 hmul hperiod hg z hz
  have hbound := hlevel z hz
  rw [he, norm_div, Complex.norm_intCast, Complex.norm_ofNat] at hbound ⊢
  have hmabs : |m| ≤ 2 := by
    exact_mod_cast (show |(m : ℝ)| ≤ 2 by linarith)
  have hmod := Int.odd_iff.mp (odd_abs.mpr hm)
  have hn := abs_nonneg m
  have habs : |m| = 1 := by omega
  have hreal : |(m : ℝ)| = 1 := by exact_mod_cast habs
  rw [hreal]

end Langlands.RealCoveringGroups
