import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixInvolution
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitDiagonal

/-! # Paired split coordinates for the odd orthogonal Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal
open Langlands.ClassicalAndExceptionalGroups
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

attribute [local instance] LieRing.ofAssociativeRing

local notation "I" => Unit ⊕ (J ⊕ J)
local notation "I'" => (Unit ⊕ J) ⊕ J
local notation "M" => Matrix I I ℝ
local notation "P" => PB J ℝ
local notation "S₀" => (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (S J ℝ) : M)
local notation "B" => indefiniteDiagonal (Unit ⊕ J) J ℝ
local notation "a" => typeBDiagonalCartan (ι := J)

private theorem typeBEquivSo'_matrix (X : typeB J ℝ) :
    (typeBEquivSo' J ℝ X : Matrix I' I' ℝ) =
      Matrix.reindexLieEquiv (Equiv.sumAssoc Unit J J).symm (P⁻¹ * (X : M) * P) := by
  change Matrix.reindexLieEquiv (Equiv.sumAssoc Unit J J).symm
    (skewAdjointMatricesLieSubalgebraEquiv (JB J ℝ) P _ X : M) = _
  exact congrArg (Matrix.reindexLieEquiv (Equiv.sumAssoc Unit J J).symm)
    (skewAdjointMatricesLieSubalgebraEquiv_apply (JB J ℝ) P _ X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- In the signature coordinates used for the compact orthogonal product,
the diagonal split Cartan gives the paired off-diagonal matrices.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeBEquivSo'_diagonalCartan (x : J → ℝ) :
    (typeBEquivSo' J ℝ (typeBDiagonalLinearEquiv x : typeB J ℝ) : Matrix I' I' ℝ) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (-x))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (-x))ᵀ 0 := by
  let D := Matrix.diagonal x
  let X : M := Matrix.diagonal (typeBDiagonalCoordinate x)
  let Y : M := Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 (-D) (-D) 0)
  have hX : X = Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks D 0 0 (-D)) := by
    ext (i | i | i) (j | j | j) <;>
      simp [X, D, typeBDiagonalCoordinate, Matrix.diagonal_apply]
  have hXY : X * P = P * Y := by
    rw [hX]
    simp [PB, PD, Y, Matrix.fromBlocks_multiply]
  have hY : P⁻¹ * X * P = Y := by
    rw [Matrix.mul_assoc, hXY, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [typeBEquivSo'_matrix]
  change Matrix.reindexLieEquiv (Equiv.sumAssoc Unit J J).symm (P⁻¹ * X * P) = _
  rw [hY]
  ext (⟨i | i⟩ | i) (⟨j | j⟩ | j) <;>
    simp [Y, D, Matrix.reindexLieEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      orthogonalProductSplitDiagonal, Matrix.diagonal_apply] <;>
    by_cases h : i = j <;> simp [h, eq_comm]

omit [Fintype J] in
private theorem pairInterchangeMatrix_apply (i j : I) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (JD J ℝ) : M) i j =
      if j = typeBMatrixOpposite i then 1 else 0 := by
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [JD, typeBMatrixOpposite, Matrix.one_apply, eq_comm]

private theorem typeBMatrixInvolution_eq_pairInterchange (X : typeB J ℝ) :
    let Q : M := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (JD J ℝ)
    (typeBMatrixInvolution X : M) = Q * (X : M) * Q := by
  intro Q
  have hQ (i j : I) : Q i j = if j = typeBMatrixOpposite i then 1 else 0 :=
    pairInterchangeMatrix_apply i j
  have hQ' (i j : I) : Q i j = if i = typeBMatrixOpposite j then 1 else 0 := by
    rw [hQ]
    congr 1
    apply propext
    constructor
    · intro h
      exact ((congrArg typeBMatrixOpposite h).trans (typeBMatrixOpposite_involutive i)).symm
    · intro h
      exact ((congrArg typeBMatrixOpposite h).trans (typeBMatrixOpposite_involutive j)).symm
  have hleft (i j : I) : (Q * (X : M)) i j =
      (X : M) (typeBMatrixOpposite i) j := by
    simp [Matrix.mul_apply, hQ, ite_mul]
  ext i j
  change (X : M) (typeBMatrixOpposite i) (typeBMatrixOpposite j) = (Q * (X : M) * Q) i j
  simp [Matrix.mul_apply, hQ', mul_ite, hleft]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The odd orthogonal Lie isomorphism carries the original matrix
Cartan involution to negative transpose in signature coordinates.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem typeBEquivSo'_matrixInvolution (X : typeB J ℝ) :
    (typeBEquivSo' J ℝ (typeBMatrixInvolution X) : Matrix I' I' ℝ) =
      -(typeBEquivSo' J ℝ X : Matrix I' I' ℝ)ᵀ := by
  let Q : M := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (JD J ℝ)
  let Y := typeBEquivSo' J ℝ X
  let r : M ≃ₐ[ℝ] Matrix I' I' ℝ := Matrix.reindexAlgEquiv _ _ (Equiv.sumAssoc Unit J J).symm
  have hQP : Q * P = P * S₀ := by
    simp [Q, PB, JD, PD, s_as_blocks, Matrix.fromBlocks_multiply]
  have hPQ : P⁻¹ * Q = S₀ * P⁻¹ := by
    have hu := isUnit_det_of_invertible P
    calc
      P⁻¹ * Q = (P⁻¹ * (Q * P)) * P⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu, Matrix.mul_one]
      _ = S₀ * P⁻¹ := by
        rw [hQP, ← Matrix.mul_assoc P⁻¹ P S₀, Matrix.nonsing_inv_mul P hu, Matrix.one_mul]
  have hr : r S₀ = B := (indefiniteDiagonal_assoc J ℝ).symm
  have hmat : (Y : Matrix I' I' ℝ) = r (P⁻¹ * (X : M) * P) := typeBEquivSo'_matrix X
  have hsplit : B * B = 1 := by
    rw [indefiniteDiagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases i with i | i <;> simp
  have hY : (Y : Matrix I' I' ℝ)ᵀ * B = B * -(Y : Matrix I' I' ℝ) := by
    have h : (Y : Matrix I' I' ℝ) ∈ skewAdjointMatricesSubmodule B := Y.property
    rw [mem_skewAdjointMatricesSubmodule] at h
    exact h
  have htr : B * (Y : Matrix I' I' ℝ) * B = -(Y : Matrix I' I' ℝ)ᵀ := by
    have h := congrArg (fun Z : Matrix I' I' ℝ ↦ Z * B) hY
    rw [Matrix.mul_assoc _ B B, hsplit, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at h
    rw [h, neg_neg]
  rw [typeBEquivSo'_matrix, typeBMatrixInvolution_eq_pairInterchange]
  change r (P⁻¹ * (Q * (X : M) * Q) * P) = -(Y : Matrix I' I' ℝ)ᵀ
  have hb : P⁻¹ * (Q * (X : M) * Q) * P = S₀ * (P⁻¹ * (X : M) * P) * S₀ := by
    calc
      _ = (P⁻¹ * Q) * ((X : M) * (Q * P)) := by simp only [Matrix.mul_assoc]
      _ = (S₀ * P⁻¹) * ((X : M) * (P * S₀)) := by rw [hPQ, hQP]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hb, map_mul, map_mul, hr, ← hmat, htr]

end Langlands.RealCoveringGroups
