import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootSL2

/-! # The split orthogonal action for a long sum root

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

local notation "F" => Fin 2
local notation "I" => Fin 2 ⊕ Fin 2
local notation "M" => Matrix I I ℝ

private def negativePlaneReflection : Matrix F F ℝ :=
  Matrix.diagonal ![1, -1]

private theorem negativePlaneReflection_transpose :
    negativePlaneReflectionᵀ = negativePlaneReflection := by
  rw [negativePlaneReflection, Matrix.diagonal_transpose]

private theorem negativePlaneReflection_sq :
    negativePlaneReflection * negativePlaneReflection = 1 := by
  rw [negativePlaneReflection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

private def longSumRootChange : M :=
  Matrix.fromBlocks 1 0 0 negativePlaneReflection

private theorem longSumRootChange_transpose :
    longSumRootChangeᵀ = longSumRootChange := by
  simp [longSumRootChange, Matrix.fromBlocks_transpose, negativePlaneReflection_transpose]

private theorem longSumRootChange_sq : longSumRootChange * longSumRootChange = 1 := by
  simp [longSumRootChange, Matrix.fromBlocks_multiply, negativePlaneReflection_sq,
    Matrix.fromBlocks_one]

private theorem longSumRootChange_preserves_form :
    longSumRootChange * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ * longSumRootChange =
      LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ := by
  have h : LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ =
      Matrix.fromBlocks (1 : Matrix F F ℝ) 0 0 (-1) := by
    ext (i | i) (j | j) <;> simp [LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h]
  simp [longSumRootChange, Matrix.fromBlocks_multiply, neg_mul,
    negativePlaneReflection_sq]

/-- The long sum-root action is obtained from the difference-root
action by exchanging the two isotropic lines of the second
paired plane. In definite coordinates this negates its negative axis.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalLongSumRootSL2 : RealCoveringGroup.RealSL 2 →* Matrix.SpecialLinearGroup I ℝ where
  toFun g := ⟨longSumRootChange * (orthogonalLongRootSL2 g).val * longSumRootChange, by
    have h := congrArg Matrix.det longSumRootChange_sq
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul, (orthogonalLongRootSL2 g).property, mul_one, h]⟩
  map_one' := by
    apply Subtype.ext
    change longSumRootChange * (orthogonalLongRootSL2 1).val * longSumRootChange = 1
    rw [map_one, Matrix.SpecialLinearGroup.coe_one, mul_one, longSumRootChange_sq]
  map_mul' g h := by
    apply Subtype.ext
    change longSumRootChange * (orthogonalLongRootSL2 (g*h)).val * longSumRootChange =
      (longSumRootChange * (orthogonalLongRootSL2 g).val * longSumRootChange) *
        (longSumRootChange * (orthogonalLongRootSL2 h).val * longSumRootChange)
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc longSumRootChange longSumRootChange, longSumRootChange_sq, one_mul]

/-- The matrix entries of the long sum-root inclusion are continuous.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem continuous_orthogonalLongSumRootSL2_matrix :
    Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ (orthogonalLongSumRootSL2 g).val) := by
  change Continuous (fun g ↦ longSumRootChange * (orthogonalLongRootSL2 g).val * longSumRootChange)
  exact (continuous_const.matrix_mul continuous_orthogonalLongRootSL2_matrix).matrix_mul
    continuous_const

/-- The long sum-root action preserves the signature $(2,2)$ form.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongSumRootSL2_preserves_form (g : RealCoveringGroup.RealSL 2) :
    (orthogonalLongSumRootSL2 g).valᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
      (orthogonalLongSumRootSL2 g).val = LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ := by
  let A := (orthogonalLongRootSL2 g).val
  change (longSumRootChange * A * longSumRootChange)ᵀ *
    LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
    (longSumRootChange * A * longSumRootChange) = _
  calc
    _ = longSumRootChange *
        (Aᵀ * (longSumRootChange * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
          longSumRootChange) * A) * longSumRootChange := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, longSumRootChange_transpose]
    _ = _ := by
      rw [longSumRootChange_preserves_form, orthogonalLongRootSL2_preserves_form,
        longSumRootChange_preserves_form]

/-- Transposition intertwines the long sum-root inclusion in
definite coordinates.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongSumRootSL2_transpose (g : RealCoveringGroup.RealSL 2) :
    orthogonalLongSumRootSL2 (Matrix.SpecialLinearGroup.transpose g) =
      Matrix.SpecialLinearGroup.transpose (orthogonalLongSumRootSL2 g) := by
  apply Subtype.ext
  change longSumRootChange *
      (orthogonalLongRootSL2 (Matrix.SpecialLinearGroup.transpose g)).val * longSumRootChange =
    (longSumRootChange * (orthogonalLongRootSL2 g).val * longSumRootChange)ᵀ
  rw [orthogonalLongRootSL2_transpose]
  simp only [Matrix.SpecialLinearGroup.transpose, Matrix.transpose_mul,
    longSumRootChange_transpose, Matrix.mul_assoc]

private theorem negativePlaneReflection_rotation (t : ℝ) :
    negativePlaneReflection * (sl2Rotation t).val * negativePlaneReflection =
      (sl2Rotation (-t)).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negativePlaneReflection, sl2Rotation, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- A long sum-root rotation has opposite parameters in the two
definite factors.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongSumRootSL2_rotation (t : ℝ) :
    (orthogonalLongSumRootSL2 (sl2Rotation t)).val =
      Matrix.fromBlocks (sl2Rotation t).val 0 0 (sl2Rotation (-t)).val := by
  change longSumRootChange * (orthogonalLongRootSL2 (sl2Rotation t)).val * longSumRootChange = _
  rw [orthogonalLongRootSL2_rotation]
  simp [longSumRootChange, Matrix.fromBlocks_multiply, negativePlaneReflection_rotation]

/-- For the long sum root the two paired planes have equal
hyperbolic parameters.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongSumRootSL2_diagonal (t : ℝ) :
    (orthogonalLongSumRootSL2 (sl2Diagonal t)).val =
      Matrix.fromBlocks (Matrix.diagonal ![Real.cosh t, Real.cosh t])
        (Matrix.diagonal ![Real.sinh t, Real.sinh t])
        (Matrix.diagonal ![Real.sinh t, Real.sinh t])
        (Matrix.diagonal ![Real.cosh t, Real.cosh t]) := by
  change longSumRootChange * (orthogonalLongRootSL2 (sl2Diagonal t)).val * longSumRootChange = _
  rw [orthogonalLongRootSL2_diagonal]
  simp only [longSumRootChange, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, negativePlaneReflection]
  congr 1 <;> simp only [Matrix.diagonal_mul_diagonal] <;>
    congr 1 <;> funext i <;> fin_cases i <;> simp

private theorem longSumRootChange_conj_cartan (x y : ℝ) :
    longSumRootChange * orthogonalLongSplitCartan x (-y) * longSumRootChange =
      orthogonalLongSplitCartan x y := by
  simp only [orthogonalLongSplitCartan, longSumRootChange, Real.cosh_neg, Real.sinh_neg,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    Matrix.mul_one, add_zero, zero_add, negativePlaneReflection]
  congr 1 <;> simp only [Matrix.diagonal_mul_diagonal] <;>
    congr 1 <;> funext i <;> fin_cases i <;> simp

/-- The split Cartan acts on the upper unipotent subgroup of the long
sum-root inclusion by the character $e^{x+y}$.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongSumRootSL2_cartan_mul_unipotent (x y u : ℝ) :
    orthogonalLongSplitCartan x y * (orthogonalLongSumRootSL2 (sl2Unipotent u)).val =
      (orthogonalLongSumRootSL2 (sl2Unipotent (Real.exp (x + y) * u))).val *
        orthogonalLongSplitCartan x y := by
  let A := orthogonalLongSplitCartan x (-y)
  let U := (orthogonalLongRootSL2 (sl2Unipotent u)).val
  let V := (orthogonalLongRootSL2 (sl2Unipotent (Real.exp (x + y) * u))).val
  have h : A * U = V * A := by
    simpa only [A, U, V, sub_neg_eq_add] using
      orthogonalLongRootSL2_cartan_mul_unipotent x (-y) u
  have hmul (X Y : M) :
      (longSumRootChange * X * longSumRootChange) * (longSumRootChange * Y * longSumRootChange) =
        longSumRootChange * (X * Y) * longSumRootChange := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc longSumRootChange longSumRootChange, longSumRootChange_sq, one_mul]
  rw [← longSumRootChange_conj_cartan x y]
  change (longSumRootChange * A * longSumRootChange) * (longSumRootChange * U * longSumRootChange) =
    (longSumRootChange * V * longSumRootChange) * (longSumRootChange * A * longSumRootChange)
  rw [hmul, hmul, h]

end Langlands.RealCoveringGroups
