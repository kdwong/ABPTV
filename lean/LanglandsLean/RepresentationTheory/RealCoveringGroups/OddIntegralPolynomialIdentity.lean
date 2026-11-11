import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial extension from all positive odd integral parameters

The exact infinite set of parameters 2n+1 determines a complex polynomial.
Once the original spherical coefficients have polynomial dependence,
their identities at every such parameter extend to every complex value.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- Exact equality at every positive odd integer determines the entire
complex polynomial, including all singular parameter values.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem polynomial_eq_of_eval_positive_odd_eq (p q : Polynomial ℂ)
    (h : ∀ n : ℕ, p.eval (2 * (n : ℂ) + 1) = q.eval (2 * (n : ℂ) + 1)) : p = q := by
  have hi : Function.Injective (fun n : ℕ ↦ 2 * (n : ℂ) + 1) := by
    intro n m hnm
    apply Nat.cast_injective (R := ℂ)
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (add_right_cancel hnm)
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective hi).mono
  rintro z ⟨n, rfl⟩
  exact h n

/-- Polynomial dependence and exact agreement at all positive odd
integral parameters imply agreement at every complex parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem eq_of_polynomial_dependence_and_positive_odd_eq
    (f g : ℂ → ℂ)
    (hf : ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z)
    (hg : ∃ q : Polynomial ℂ, ∀ z, g z = q.eval z)
    (h : ∀ n : ℕ, f (2 * (n : ℂ) + 1) = g (2 * (n : ℂ) + 1)) : f = g := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have heq : p = q := polynomial_eq_of_eval_positive_odd_eq p q (fun n ↦
    (hp _).symm.trans ((h n).trans (hq _)))
  funext z
  rw [hp z, hq z, heq]

end Langlands.RealCoveringGroups
