import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

/-!
# Finite products for the normalized rank-one scalars

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The scalar product is a formula over a field. It is not a definition of
the standard intertwining operator. Comparison with the compact integral
belongs to `RankOneFourierScalars` and `RankOneMultiplicityScalars`.
Ordinary evaluation requires nonzero denominators.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {F : Type*} [Field F]

/-- The finite product with initial factor `(a - z) / (a + z)` and step two.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def rankOneScalarProduct (a z : F) (n : ℕ) : F :=
  ∏ j ∈ Finset.range n, (a + 2 * (j : F) - z) / (a + 2 * (j : F) + z)

@[simp] theorem rankOneScalarProduct_zero (a z : F) : rankOneScalarProduct a z 0 = 1 := by
  simp [rankOneScalarProduct]

theorem rankOneScalarProduct_succ (a z : F) (n : ℕ) :
    rankOneScalarProduct a z (n + 1) =
      rankOneScalarProduct a z n * (a + 2 * (n : F) - z) / (a + 2 * (n : F) + z) := by
  simp only [rankOneScalarProduct, Finset.prod_range_succ, mul_div_assoc]

theorem rankOneScalarProduct_denominator_ne_zero
    {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) (j : ℕ) :
    (a : ℂ) + 2 * (j : ℂ) + z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at he
  norm_num at he
  have hj := Nat.cast_nonneg (α := ℝ) j
  linarith

end Langlands.RealCoveringGroups
