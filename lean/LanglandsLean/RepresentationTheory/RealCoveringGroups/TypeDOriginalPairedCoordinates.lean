import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicFiniteCommonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitDiagonal

/-! # The original Cartan in paired even orthogonal coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure isCartanSubalgebra_typeDDiagonalCartan isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

section PairedMatrix

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "P" => PD J ℝ

private theorem typeDEquivSo'_matrix (X : typeD J ℝ) :
    (typeDEquivSo' J ℝ X : M) = P⁻¹ * (X : M) * P := by
  unfold typeDEquivSo'
  unfold typeD at X ⊢
  rw [LieEquiv.trans_apply, LieEquiv.ofEq_apply, skewAdjointMatricesLieSubalgebraEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal even orthogonal Cartan becomes off-diagonal
in the paired signature coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeDEquivSo'_diagonalCartan (x : J → ℝ) :
    (typeDEquivSo' J ℝ (typeDDiagonalLinearEquiv x : typeD J ℝ) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (-x))
        (orthogonalProductSplitDiagonal (Function.Embedding.refl J) (-x))ᵀ 0 := by
  let D := Matrix.diagonal x
  let X : M := Matrix.diagonal (signedDiagonalCoordinate x)
  let Y : M := Matrix.fromBlocks 0 (-D) (-D) 0
  have hX : X = Matrix.fromBlocks D 0 0 (-D) := by
    ext (i | i) (j | j) <;>
      simp [X, D, signedDiagonalCoordinate, Matrix.diagonal_apply]
  have hXY : X * P = P * Y := by
    rw [hX]
    simp [PD, Y, Matrix.fromBlocks_multiply]
  have hY : P⁻¹ * X * P = Y := by
    rw [Matrix.mul_assoc, hXY, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [typeDEquivSo'_matrix]
  change P⁻¹ * X * P = _
  rw [hY]
  ext (i | i) (j | j) <;>
    simp [Y, D, Matrix.transpose_apply, orthogonalProductSplitDiagonal, Matrix.diagonal_apply] <;>
    by_cases h : i = j <;> simp [h, eq_comm]

/-- Negative transpose is the Cartan involution in the paired signature coordinates. -/
theorem typeDEquivSo'_matrixInvolution (X : typeD J ℝ) :
    (typeDEquivSo' J ℝ (typeDMatrixInvolution X) : M) =
      -(typeDEquivSo' J ℝ X : M)ᵀ := by
  have hP : P⁻¹ = ⅟(2 : ℝ) • Pᵀ := Matrix.inv_eq_right_inv (pd_inv J ℝ)
  rw [typeDEquivSo'_matrix, typeDEquivSo'_matrix, typeDMatrixInvolution_matrix, hP,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, Matrix.mul_assoc]

end PairedMatrix

end Langlands.RealCoveringGroups
