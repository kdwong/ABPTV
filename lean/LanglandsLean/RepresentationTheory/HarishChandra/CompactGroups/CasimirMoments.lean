import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moments of a nonnegative operator -/

namespace Langlands.HarishChandra.Casimir

variable {a e b c L M t u : ℝ}

/-- Bound for the second moment by the first and an upper bound
for the third.

Blueprint: harish_chandra.casimir_moments
-/
theorem second_moment (hp : ∀ x y : ℝ, 0 ≤ a * x^2 + 2 * e * x * y + b * y^2)
    (hc : 0 ≤ c) (hb : b ≤ c) : e^2 ≤ a * (c + 1) := by
  have h : 0 < c + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ h
  linarith only [hp (c+1) (-e), mul_le_mul_of_nonneg_right (show b ≤ c + 1 by linarith)
    (sq_nonneg e)]

/-- A lower bound for the reciprocal square root of the least eigenvalue.

Blueprint: harish_chandra.casimir_moments
-/
theorem scale_lower_bound (hp : ∀ x y : ℝ, 0 ≤ a * x^2 + 2 * e * x * y + b * y^2)
    (hc : 0 ≤ c) (hb : b ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 1 ≤ L * t + u) (hu : u^2 ≤ e) (ha : a ≤ M * t) :
    1 ≤ 8 * (L^4 + M * (c + 1)) * t := by
  have h₁ : 1 ≤ 2 * (L*t)^2 + 2 * e := by
    linarith only [sq_le_sq' (show -(L*t+u) ≤ 1 by linarith only [h]) h,
      sq_nonneg (L*t-u),hu]
  have h₂ := sq_le_sq' (show -(2 * (L*t)^2 + 2 * e) ≤ 1 by linarith only [h₁]) h₁
  have h₃ : t^4 ≤ t := pow_le_of_le_one ht ht' (by decide)
  have h₄ := (second_moment hp hc hb).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))
  linarith only [h₂, sq_nonneg ((L*t)^2-e), mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ L^4 by positivity), h₄]

end Langlands.HarishChandra.Casimir
