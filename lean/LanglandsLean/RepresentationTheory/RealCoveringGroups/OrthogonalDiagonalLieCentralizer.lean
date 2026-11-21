import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The matrix centralizer of an orthogonal Lie algebra in diagonal coordinates -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ

private theorem single_sub_single_mem_skewAdjoint_diagonal (s : J → ℝ) (i j : J) :
    single i j (s j) - single j i (s i) ∈ skewAdjointMatricesLieSubalgebra (diagonal s) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  let X : M := single i j (s j) - single j i (s i)
  change Xᵀ * diagonal s = diagonal s * -X
  ext a b
  simp only [X, transpose_sub, transpose_single, sub_mul, neg_sub, mul_sub,
    Matrix.sub_apply, mul_diagonal, diagonal_mul]
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    by_cases ha' : a = j <;> by_cases hb' : b = i <;>
    simp_all [Matrix.single, eq_comm, mul_comm]

set_option maxHeartbeats 1200000 in
/-- In dimension at least three the commutant of the skew-adjoint Lie algebra
of a nondegenerate diagonal real form consists of scalar matrices.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem eq_smul_one_of_commutes_skewAdjoint_diagonal (hn : 2 < Fintype.card J)
    (s : J → ℝ) (hs : ∀ i, s i ≠ 0) (A : M)
    (hA : ∀ X ∈ skewAdjointMatricesLieSubalgebra (diagonal s), Commute A X) :
    ∃ c : ℝ, A = c • (1 : M) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hn
  have other (i j : J) : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra h
    have he (x : J) : x = i ∨ x = j := by
      by_cases hx : x = i
      · exact Or.inl hx
      · exact Or.inr (not_not.mp fun hx' ↦ h ⟨x, hx, hx'⟩)
    rcases he a with ha | ha <;> rcases he b with hb | hb <;>
      rcases he c with hc | hc <;> simp_all
  have hzero (i j : J) (hij : i ≠ j) : A i j = 0 := by
    obtain ⟨k, hki, hkj⟩ := other i j
    have h := congrArg (fun X : M ↦ X i k)
      (hA _ (single_sub_single_mem_skewAdjoint_diagonal s j k)).eq
    simp only [mul_sub, sub_mul, Matrix.sub_apply, mul_single_apply_same,
      mul_single_apply_of_ne (s j) k j i k hkj, single_mul_apply_of_ne (s k) j k i k hij,
      single_mul_apply_of_ne (s j) k j i k hki.symm, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hs k)
  have hdiag (i j : J) : A i i = A j j := by
    by_cases hij : i = j
    · simp [hij]
    have h := congrArg (fun X : M ↦ X i j)
      (hA _ (single_sub_single_mem_skewAdjoint_diagonal s i j)).eq
    simp only [mul_sub, sub_mul, Matrix.sub_apply, mul_single_apply_same,
      mul_single_apply_of_ne (s i) j i i j (Ne.symm hij), single_mul_apply_same,
      single_mul_apply_of_ne (s i) j i i j hij, sub_zero] at h
    exact mul_right_cancel₀ (hs j) (h.trans (mul_comm _ _))
  refine ⟨A a a, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hdiag i a
  · simp [hij, hzero i j hij]

/-- A matrix commuting with the skew-adjoint Lie algebra and preserving
the nondegenerate diagonal form is the identity or its negative.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem eq_one_or_neg_one_of_commutes_skewAdjoint_diagonal (hn : 2 < Fintype.card J)
    (s : J → ℝ) (hs : ∀ i, s i ≠ 0) (A : M)
    (hA : ∀ X ∈ skewAdjointMatricesLieSubalgebra (diagonal s), Commute A X)
    (hform : Aᵀ * diagonal s * A = diagonal s) :
    A = 1 ∨ A = -1 := by
  obtain ⟨a, _, _, _⟩ := Fintype.two_lt_card_iff.mp hn
  obtain ⟨c, rfl⟩ := eq_smul_one_of_commutes_skewAdjoint_diagonal hn s hs A hA
  have h := congrArg (fun X : M ↦ X a a) hform
  simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at h
  have hsq : c * c = 1 := mul_right_cancel₀ (hs a) (by simpa [mul_assoc] using h)
  have hz : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    have hc : c = 1 := by linarith
    simp [hc]
  · right
    have hc : c = -1 := by linarith
    simp [hc]

end Langlands.RealCoveringGroups
