import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Reflection and nonzero mass of the exact compact rank-one kernel

Reflection of the original compact integration parameter is handled by
its actual pi-periodicity and two changes of variables. The original
positive real mass gives a nonzero complex mass.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Reflection preserves the original compact kernel integral for a
scalar function with the actual period pi.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_integral_neg_of_periodic
    (n : ℕ) (F : ℝ → ℂ) (hF : Function.Periodic F Real.pi) :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F (-t)) =
      ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F t := by
  let q : ℝ → ℂ := fun t ↦ (Real.sin t : ℂ) ^ (2 * n) * F t
  have hsin (t : ℝ) : (- (Real.sin t : ℂ)) ^ (2 * n) =
      (Real.sin t : ℂ) ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hperiod (t : ℝ) : q (t + Real.pi) = q t := by
    dsimp [q]
    rw [Real.sin_add_pi, Complex.ofReal_neg, hsin, hF t]
  have hneg (t : ℝ) : q (-t) = (Real.sin t : ℂ) ^ (2 * n) * F (-t) := by
    dsimp [q]
    rw [Real.sin_neg, Complex.ofReal_neg, hsin]
  calc
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) * F (-t)) =
        ∫ t in (0 : ℝ)..Real.pi, q (-t) := by simp only [hneg]
    _ = ∫ t in -Real.pi..0, q t := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg q
        (a := (0 : ℝ)) (b := Real.pi)
    _ = ∫ t in -Real.pi..0, q (t + Real.pi) := by simp only [hperiod]
    _ = ∫ t in (0 : ℝ)..Real.pi, q t := by
      simpa only [neg_add_cancel, zero_add] using
        intervalIntegral.integral_comp_add_right q Real.pi
          (a := -Real.pi) (b := (0 : ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact kernel has nonzero complex mass for every
nonnegative integral exponent, including the constant kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem evenSineKernel_complex_mass_ne_zero (n : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 := by
  have hc : Continuous (fun t : ℝ ↦ Real.sin t ^ (2 * n)) :=
    Real.continuous_sin.pow _
  have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi
  have hcast :
      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) =
        ((∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n)) : ℝ) := by
    have h := Complex.ofRealCLM.intervalIntegral_comp_comm hi
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using h
  rw [hcast]
  exact_mod_cast ne_of_gt (evenSineKernel_mass_pos n)

end Langlands.RealCoveringGroups
