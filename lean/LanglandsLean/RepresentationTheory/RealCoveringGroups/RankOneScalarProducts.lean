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

/-- Reversing the factors gives the descending product in ABPTV (13.14).

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneScalarProduct_reverse (a z : F) (n : ℕ) :
    rankOneScalarProduct a z n =
      ∏ j ∈ Finset.range n,
        (a + 2 * ((n - 1 - j : ℕ) : F) - z) /
          (a + 2 * ((n - 1 - j : ℕ) : F) + z) := by
  exact (Finset.prod_range_reflect
    (fun j : ℕ ↦ (a + 2 * (j : F) - z) / (a + 2 * (j : F) + z)) n).symm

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

/-- The normalized outward recurrence determines every finite product.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem eq_rankOneScalarProduct_of_recurrence
    (a z : F) (c : ℕ → F) (hc : c 0 = 1)
    (hden : ∀ j : ℕ, a + 2 * (j : F) + z ≠ 0)
    (hstep : ∀ j : ℕ,
      c (j + 1) * (a + 2 * (j : F) + z) = c j * (a + 2 * (j : F) - z)) :
    ∀ n, c n = rankOneScalarProduct a z n := by
  intro n
  induction n with
  | zero => simpa using hc
  | succ n ih =>
      rw [rankOneScalarProduct_succ]
      apply (eq_div_iff (hden n)).mpr
      simpa only [ih] using hstep n

/-- A polynomial numerator and denominator represent the product at every ordinary value.
The denominator is nonzero whenever the initial coefficient is positive real.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneScalarProduct_rational (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (∀ z : ℂ, q.eval z = ∏ j ∈ Finset.range n, ((a : ℂ) + 2 * (j : ℂ) + z)) ∧
      ∀ z : ℂ, rankOneScalarProduct (a : ℂ) z n = p.eval z / q.eval z := by
  let p : Polynomial ℂ := ∏ j ∈ Finset.range n,
    (Polynomial.C ((a : ℂ) + 2 * (j : ℂ)) - Polynomial.X)
  let q : Polynomial ℂ := ∏ j ∈ Finset.range n,
    (Polynomial.C ((a : ℂ) + 2 * (j : ℂ)) + Polynomial.X)
  have hqeval (z : ℂ) :
      q.eval z = ∏ j ∈ Finset.range n, ((a : ℂ) + 2 * (j : ℂ) + z) := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
  refine ⟨p, q, ?_, hqeval, fun z ↦ ?_⟩
  · intro hq
    have h := hqeval 0
    rw [hq, Polynomial.eval_zero] at h
    have hn : (∏ j ∈ Finset.range n, ((a : ℂ) + 2 * (j : ℂ) + 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        rankOneScalarProduct_denominator_ne_zero ha (by simp) j
    exact hn h.symm
  · simp only [rankOneScalarProduct, p, q, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Finset.prod_div_distrib]

/-- All three initial factors and the two minimal scalars of Lemma 13.13.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneScalarProduct_initial_values (z : F) :
    rankOneScalarProduct 1 z 0 = 1 ∧
    rankOneScalarProduct (3 / 2) z 0 = 1 ∧
    rankOneScalarProduct 1 z 1 = (1 - z) / (1 + z) ∧
    rankOneScalarProduct (1 / 2) z 1 = (1 / 2 - z) / (1 / 2 + z) ∧
    rankOneScalarProduct (3 / 2) z 1 = (3 / 2 - z) / (3 / 2 + z) := by
  simp [rankOneScalarProduct]

end Langlands.RealCoveringGroups
