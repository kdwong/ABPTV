import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic

/-! # Positive and negative coordinates of an orthogonal block extension

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {A B U V P Q : Type*}

/-- Regroup the active and complementary positive coordinates in
the first summand and the negative coordinates in the second.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalRootBlockCoordinates (p : A ⊕ U ≃ P) (q : B ⊕ V ≃ Q) :
    (A ⊕ B) ⊕ (U ⊕ V) ≃ P ⊕ Q :=
  (Equiv.sumSumSumComm A B U V).trans (Equiv.sumCongr p q)

variable [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
  [DecidableEq P] [DecidableEq Q]

/-- In active and complementary coordinates the signature form is
the direct sum of the two signature forms.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalRootBlockCoordinates_form (p : A ⊕ U ≃ P) (q : B ⊕ V ≃ Q) :
    (LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ).submatrix
      (orthogonalRootBlockCoordinates p q) (orthogonalRootBlockCoordinates p q) =
    Matrix.fromBlocks (LieAlgebra.Orthogonal.indefiniteDiagonal A B ℝ) 0 0
      (LieAlgebra.Orthogonal.indefiniteDiagonal U V ℝ) := by
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.submatrix_diagonal_equiv,
    Matrix.fromBlocks_diagonal]
  congr 1
  funext i
  rcases i with ((a | b) | (u | v)) <;> rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V] [DecidableEq P] [DecidableEq Q] in
/-- Reindexing a diagonal sum of active and complementary definite
blocks gives the diagonal sum of the two full definite blocks.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalRootBlockCoordinates_blockDiagonal (p : A ⊕ U ≃ P) (q : B ⊕ V ≃ Q)
    (X : Matrix A A ℝ) (Y : Matrix B B ℝ) (Z : Matrix U U ℝ) (W : Matrix V V ℝ) :
    (Matrix.fromBlocks (Matrix.fromBlocks X 0 0 Y) 0 0 (Matrix.fromBlocks Z 0 0 W)).submatrix
      (orthogonalRootBlockCoordinates p q).symm (orthogonalRootBlockCoordinates p q).symm =
    Matrix.fromBlocks ((Matrix.fromBlocks X 0 0 Z).submatrix p.symm p.symm) 0 0
      ((Matrix.fromBlocks Y 0 0 W).submatrix q.symm q.symm) := by
  ext i j
  obtain ⟨i, rfl⟩ := (Equiv.sumCongr p q).surjective i
  obtain ⟨j, rfl⟩ := (Equiv.sumCongr p q).surjective j
  rcases i with ((a | u) | (b | v)) <;> rcases j with ((a' | u') | (b' | v')) <;>
    simp [orthogonalRootBlockCoordinates, Equiv.sumSumSumComm, Matrix.submatrix_apply]

end Langlands.RealCoveringGroups
