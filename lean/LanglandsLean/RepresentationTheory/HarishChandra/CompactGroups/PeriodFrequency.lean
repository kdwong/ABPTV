import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.IntegralDirections
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The frequency of a periodic infinitesimal eigenfunction -/

noncomputable section

open Real

namespace Langlands.HarishChandra.Casimir

set_option maxHeartbeats 1200000 in
/-- A nonzero periodic coefficient with purely imaginary exponent has integral frequency.

Blueprint: harish_chandra.period_frequency
-/
theorem period_frequency {f : ℝ → ℂ} (s : ℝ) (h₀ : f 0 ≠ 0) (h : f (2 * π) = f 0)
    (hd : ∀ t, HasDerivAt f ((s : ℂ) * Complex.I * f t) t) :
    ∃ n : ℤ, s = (n : ℝ) := by
  let c := (s : ℂ) * Complex.I
  let g (t : ℝ) := Complex.exp (-c * (t : ℂ)) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hr : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have ha := ((hr.const_mul (-c)).cexp).mul (hd t)
    unfold g
    exact ha.congr_deriv (by unfold c; ring)
  have he := is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt)
    (fun x ↦ (hg x).deriv) (2 * π) 0
  unfold g at he
  rw [h,Complex.ofReal_zero,mul_zero,Complex.exp_zero] at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (mul_right_cancel₀ h₀ he)
  refine ⟨-n,Complex.ofReal_injective ?_⟩
  have hnz : 2 * (π : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  apply mul_right_cancel₀ hnz
  rw [Complex.ofReal_intCast,Int.cast_neg,neg_mul,← hn]
  unfold c
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Langlands.HarishChandra.Casimir
