import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Infinitesimal rotations for a nondegenerate diagonal quadratic form

The elementary skew-adjoint matrices have support on two indices. The
skew-adjoint equations express an arbitrary skew-adjoint matrix as a
linear combination of these matrices.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] LieRing.ofAssociativeRing

/-- The skew-adjoint generator on two coordinates of a diagonal form.
The nonzero entries of the diagonal form are denoted by (s_i). -/
def orthogonalDiagonalGenerator (s : ι → ℝ) (i j : ι) : Matrix ι ι ℝ :=
  Matrix.single j i 1 - (s j / s i) • Matrix.single i j 1

/-- The skew-adjoint condition for the diagonal form, evaluated at entries.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem mem_skewAdjointDiagonal_iff (s : ι → ℝ) (X : Matrix ι ι ℝ) :
    X ∈ skewAdjointMatricesLieSubalgebra (diagonal s) ↔
      ∀ i j, X j i * s j = -(s i * X i j) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * diagonal s = diagonal s * (-X) ↔ _
  constructor
  · intro h i j
    have he := congrArg (fun A : Matrix ι ι ℝ ↦ A i j) h
    simpa only [mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply, mul_neg] using he
  · intro h
    ext i j
    simpa only [mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply, mul_neg] using h i j

/-- Every elementary generator is skew-adjoint for the original diagonal
form.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem orthogonalDiagonalGenerator_mem (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) (i j : ι) :
    orthogonalDiagonalGenerator s i j ∈ skewAdjointMatricesLieSubalgebra (diagonal s) := by
  rw [mem_skewAdjointDiagonal_iff]
  intro p q
  by_cases hij : i = j
  · subst j
    simp [orthogonalDiagonalGenerator, div_self (hs i)]
  simp only [orthogonalDiagonalGenerator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hji : q = j ∧ p = i
  · obtain ⟨rfl, rfl⟩ := hji
    simp [hij, Ne.symm hij]
    rw [mul_comm (s p), div_mul_cancel₀ _ (hs p)]
  by_cases hij' : q = i ∧ p = j
  · obtain ⟨rfl, rfl⟩ := hij'
    simp [hij, Ne.symm hij]
    rw [div_mul_cancel₀ _ (hs q)]
  · have h₁ : ¬(j = q ∧ i = p) := fun h ↦ hji ⟨h.1.symm, h.2.symm⟩
    have h₂ : ¬(i = q ∧ j = p) := fun h ↦ hij' ⟨h.1.symm, h.2.symm⟩
    have h₃ : ¬(j = p ∧ i = q) := fun h ↦ hij' ⟨h.2.symm, h.1.symm⟩
    have h₄ : ¬(i = p ∧ j = q) := fun h ↦ hji ⟨h.2.symm, h.1.symm⟩
    simp [h₁, h₂, h₃, h₄]

/-- An explicit spanning formula for the orthogonal Lie algebra of the
nondegenerate diagonal form.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem orthogonalDiagonal_eq_sum_generators (s : ι → ℝ) (hs : ∀ i, s i ≠ 0)
    (X : Matrix ι ι ℝ) (hX : X ∈ skewAdjointMatricesLieSubalgebra (diagonal s)) :
    X = (1 / 2 : ℝ) • ∑ i, ∑ j, X j i • orthogonalDiagonalGenerator s i j := by
  ext p q
  have h := (mem_skewAdjointDiagonal_iff s X).mp hX p q
  have he : X q p * (s q / s p) = -X p q := by
    rw [← mul_div_assoc, h, neg_div, mul_comm (s p) (X p q), mul_div_cancel_right₀ _ (hs p)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, orthogonalDiagonalGenerator, Matrix.sub_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply, mul_ite, mul_zero, mul_one]
  have hsum (k l : ι) (f : ι → ι → ℝ) :
      (∑ i, ∑ j, if j = l ∧ i = k then f i j else 0) = f k l := by
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum q p]
  have hswap (i j : ι) : (i = p ∧ j = q) ↔ (j = q ∧ i = p) := and_comm
  simp_rw [hswap]
  rw [hsum p q, he]
  ring

end Langlands.ClassicalAndExceptionalGroups
