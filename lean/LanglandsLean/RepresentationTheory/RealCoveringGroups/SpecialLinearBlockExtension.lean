import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Real.Basic

/-! # Extension by the identity on complementary coordinates

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {A U P : Type*} [Fintype A] [Fintype U] [Fintype P]
  [DecidableEq A] [DecidableEq U] [DecidableEq P]

private def blockExtend (e : A ⊕ U ≃ P) (X : Matrix A A ℝ) : Matrix P P ℝ :=
  (Matrix.fromBlocks X 0 0 (1 : Matrix U U ℝ)).submatrix e.symm e.symm

private theorem blockExtend_det (e : A ⊕ U ≃ P) (X : Matrix A A ℝ) :
    (blockExtend e X).det = X.det := by
  rw [blockExtend, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- A special linear matrix on the active coordinates is extended
by the identity on the complementary coordinates.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def specialLinearExtendByIdentity (e : A ⊕ U ≃ P) :
    Matrix.SpecialLinearGroup A ℝ →* Matrix.SpecialLinearGroup P ℝ where
  toFun X := ⟨blockExtend e X.val, (blockExtend_det e _).trans X.property⟩
  map_one' := by
    apply Subtype.ext
    change blockExtend e 1 = 1
    rw [blockExtend, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' X Y := by
    apply Subtype.ext
    change blockExtend e (X.val * Y.val) = blockExtend e X.val * blockExtend e Y.val
    rw [blockExtend, blockExtend, blockExtend, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp

/-- The underlying matrix is the reindexed block extension.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem specialLinearExtendByIdentity_matrix (e : A ⊕ U ≃ P)
    (X : Matrix.SpecialLinearGroup A ℝ) :
    (specialLinearExtendByIdentity e X).val =
      (Matrix.fromBlocks X.val 0 0 (1 : Matrix U U ℝ)).submatrix e.symm e.symm :=
  rfl

/-- Block extension commutes with transposition.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem specialLinearExtendByIdentity_transpose (e : A ⊕ U ≃ P)
    (X : Matrix.SpecialLinearGroup A ℝ) :
    specialLinearExtendByIdentity e (Matrix.SpecialLinearGroup.transpose X) =
      Matrix.SpecialLinearGroup.transpose (specialLinearExtendByIdentity e X) := by
  apply Subtype.ext
  change blockExtend e X.valᵀ = (blockExtend e X.val)ᵀ
  simp [blockExtend, Matrix.fromBlocks_transpose]

/-- An intertwining identity on the active coordinates extends by the
identity on the complementary coordinates whenever the intertwiner
has zero mixed blocks.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem specialLinearExtendByIdentity_mul_eq
    (e : A ⊕ U ≃ P) (S : Matrix P P ℝ) (T : Matrix A A ℝ) (C : Matrix U U ℝ)
    (hS : S.submatrix e e = Matrix.fromBlocks T 0 0 C)
    (X Y : Matrix.SpecialLinearGroup A ℝ) (hXY : T * X.val = Y.val * T) :
    S * (specialLinearExtendByIdentity e X).val =
      (specialLinearExtendByIdentity e Y).val * S := by
  have hs : S = (Matrix.fromBlocks T 0 0 C).submatrix e.symm e.symm := by
    ext i j
    have h := congrArg (fun M : Matrix (A ⊕ U) (A ⊕ U) ℝ ↦ M (e.symm i) (e.symm j)) hS
    simpa only [Matrix.submatrix_apply, e.apply_symm_apply] using h
  rw [specialLinearExtendByIdentity_matrix, specialLinearExtendByIdentity_matrix, hs]
  simp only [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hXY]

/-- If the active and complementary coordinates are orthogonal for
a form, block extension preserves the full form whenever the active
matrix preserves its restriction.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem specialLinearExtendByIdentity_preserves_form
    (e : A ⊕ U ≃ P) (S : Matrix P P ℝ) (T : Matrix A A ℝ) (C : Matrix U U ℝ)
    (hS : S.submatrix e e = Matrix.fromBlocks T 0 0 C)
    (X : Matrix.SpecialLinearGroup A ℝ) (hX : X.valᵀ * T * X.val = T) :
    (specialLinearExtendByIdentity e X).valᵀ * S * (specialLinearExtendByIdentity e X).val =
      S := by
  have hs : S = (Matrix.fromBlocks T 0 0 C).submatrix e.symm e.symm := by
    ext i j
    have h := congrArg (fun M : Matrix (A ⊕ U) (A ⊕ U) ℝ ↦ M (e.symm i) (e.symm j)) hS
    simpa only [Matrix.submatrix_apply, e.apply_symm_apply] using h
  rw [specialLinearExtendByIdentity_matrix, hs]
  simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hX]

end Langlands.RealCoveringGroups
