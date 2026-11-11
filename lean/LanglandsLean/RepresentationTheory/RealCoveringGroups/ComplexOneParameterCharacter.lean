import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Complex one-parameter characters and their actual derivatives

Multiplicativity translates the derivative at zero. The inverse
exponential then gives a function with zero derivative on the real line.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A multiplicative complex one-parameter function is the exponential
of its actual derivative at zero.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem oneParameter_complex_eq_exp_of_hasDerivAt_zero
    (f : ℝ → ℂ) (c : ℂ) (h0 : f 0 = 1)
    (hmul : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hd0 : HasDerivAt f c 0) : ∀ t : ℝ, f t = Complex.exp ((t : ℂ) * c) := by
  have hd (t : ℝ) : HasDerivAt f (f t * c) t := by
    have hshift : HasDerivAt (fun s : ℝ ↦ f (s - t)) c t := by
      have h := hd0.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
      change HasDerivAt (fun s : ℝ ↦ f (s - t)) ((1 : ℝ) • c) t at h
      simpa only [one_smul] using h
    have h := hshift.const_mul (f t)
    have heq : (fun s : ℝ ↦ f t * f (s - t)) = f := by
      funext s
      rw [← hmul]
      congr 1 <;> ring
    rw [heq] at h
    exact h
  let g (t : ℝ) := Complex.exp (-((t : ℂ) * c)) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hcast : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      have h := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
      change HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t at h
      exact h
    have hlin : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * c)) (-c) t := by
      have h := (hcast.mul_const c).neg
      change HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * c)) (-(1 * c)) t at h
      simpa only [one_mul] using h
    have h := hlin.cexp.mul (hd t)
    have hz : Complex.exp (-((t : ℂ) * c)) * (-c) * f t +
        Complex.exp (-((t : ℂ) * c)) * (f t * c) = 0 := by ring
    change HasDerivAt g
      (Complex.exp (-((t : ℂ) * c)) * (-c) * f t +
        Complex.exp (-((t : ℂ) * c)) * (f t * c)) t at h
    rw [hz] at h
    exact h
  have hconst (t : ℝ) : g t = 1 := by
    have h := is_const_of_deriv_eq_zero
      (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
    simpa only [g, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      h0, mul_one] using h
  intro t
  calc
    f t = Complex.exp ((t : ℂ) * c) * g t := by
      dsimp only [g]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((t : ℂ) * c) := by rw [hconst, mul_one]

end Langlands.RealCoveringGroups
