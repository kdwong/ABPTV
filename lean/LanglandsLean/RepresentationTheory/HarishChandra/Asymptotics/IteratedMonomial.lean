import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.MonomialDerivative

/-! # Bounds for iterated differentiation of monomials -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : Set R}

/-- A uniform bound in terms of the degree and the number of differentiations.

Blueprint: harish_chandra.iterated_monomial
-/
theorem iterated_monomial {T : End ℂ R}
    (hT : ∀ x y, T (x*y) = (T x - x * T 1)*y + x*T y)
    {d : ℕ} {C : ℝ} (hC : 1 ≤ C) (h₁ : PolynomialEstimate S (T 1) d C)
    (hs : ∀ x ∈ S, PolynomialEstimate S (T x - x * T 1) d C)
    (p : Seminorm ℂ R) (hp : ∀ w : List R, (∀ x ∈ w, x ∈ S) → p w.prod ≤ 1)
    (n : ℕ) (w : List R) (hw : ∀ x ∈ w, x ∈ S) :
    p ((T^n) w.prod) ≤ (((w.length + n*d + 1 : ℕ) : ℝ) * C)^n := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  induction n generalizing w with
  | zero => rw [pow_zero,pow_zero,End.one_apply]; exact hp _ hw
  | succ n ih =>
    let M := w.length + (n+1)*d + 1
    have hq (v : List R) (hv : ∀ x ∈ v, x ∈ S) (hl : v.length ≤ w.length + d) :
        (p.comp (T^n)) v.prod ≤ ((M : ℝ) * C)^n := by
      refine (ih v hv).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ?_ hC₀.le) _)
      have h : v.length + n*d + 1 ≤ M := by unfold M; rw [Nat.succ_mul]; omega
      exact_mod_cast h
    rw [pow_succ T,End.mul_apply,pow_succ']
    refine (monomial_derivative hT h₁ hs (p.comp (T^n)) (by positivity) w hw hq).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC₀.le) (by positivity)
    rw [← Nat.cast_succ]
    exact_mod_cast (show w.length+1 ≤ w.length + (n+1)*d + 1 by omega)

end Langlands.HarishChandra.Jacquet
