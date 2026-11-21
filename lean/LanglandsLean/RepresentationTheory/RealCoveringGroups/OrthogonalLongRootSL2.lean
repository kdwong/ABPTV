import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import Mathlib.Algebra.Lie.Classical

/-! # The split orthogonal long-root action of the rank-one group

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

local notation "F" => Fin 2
local notation "I" => Fin 2 ⊕ Fin 2
local notation "M" => Matrix I I ℝ

private def longRootChange : M :=
  Matrix.fromBlocks (1 : Matrix F F ℝ) 1 1 (-1)

private def longRootChangeInv : M := (1 / 2 : ℝ) • longRootChange

private def longRootExchangeForm : M :=
  Matrix.fromBlocks (0 : Matrix F F ℝ) 1 1 0

private theorem longRootChange_sq :
    longRootChange * longRootChange = (2 : ℝ) • (1 : M) := by
  rw [longRootChange, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  simp [two_smul ℝ]

private theorem longRootChange_mul_inv : longRootChange * longRootChangeInv = 1 := by
  rw [longRootChangeInv, Matrix.mul_smul, longRootChange_sq, smul_smul]
  norm_num

private theorem longRootChange_inv_mul : longRootChangeInv * longRootChange = 1 := by
  rw [longRootChangeInv, Matrix.smul_mul, longRootChange_sq, smul_smul]
  norm_num

private def longRootHyperbolic (g : RealCoveringGroup.RealSL 2) : M :=
  Matrix.fromBlocks g.val 0 0 (g⁻¹).valᵀ

private theorem longRootHyperbolic_one : longRootHyperbolic 1 = 1 := by
  simp [longRootHyperbolic, Matrix.fromBlocks_one]

private theorem longRootHyperbolic_mul (g h : RealCoveringGroup.RealSL 2) :
    longRootHyperbolic (g * h) = longRootHyperbolic g * longRootHyperbolic h := by
  simp [longRootHyperbolic, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
    Matrix.fromBlocks_multiply]

private theorem longRootHyperbolic_det (g : RealCoveringGroup.RealSL 2) :
    (longRootHyperbolic g).det = 1 := by
  rw [longRootHyperbolic, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose,
    g.property, (g⁻¹).property, mul_one]

private theorem longRootChange_form :
    longRootChangeᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ * longRootChange =
      (2 : ℝ) • longRootExchangeForm := by
  have h : LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ =
      Matrix.fromBlocks (1 : Matrix F F ℝ) 0 0 (-1) := by
    ext (i | i) (j | j) <;> simp [LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h]
  simp [longRootChange, longRootExchangeForm, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, two_smul ℝ]

private theorem longRootChangeInv_form :
    longRootChangeInvᵀ * ((2 : ℝ) • longRootExchangeForm) * longRootChangeInv =
      LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ := by
  rw [← longRootChange_form]
  calc
    _ = (longRootChange * longRootChangeInv)ᵀ *
        LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
        (longRootChange * longRootChangeInv) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by simp [longRootChange_mul_inv]

private theorem longRootHyperbolic_preserves_form (g : RealCoveringGroup.RealSL 2) :
    (longRootHyperbolic g)ᵀ * longRootExchangeForm * longRootHyperbolic g =
      longRootExchangeForm := by
  have hg : (g⁻¹).val * g.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    rfl
  have ht : g.valᵀ * (g⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, hg, Matrix.transpose_one]
  simp [longRootHyperbolic, longRootExchangeForm, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, hg, ht, -Matrix.SpecialLinearGroup.coe_inv]

/-- The split long-root inclusion on two paired planes. In the
hyperbolic coordinates the rank-one group acts on the first
two coordinates by its defining representation and on the
other two by the dual representation.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalLongRootSL2 : RealCoveringGroup.RealSL 2 →* Matrix.SpecialLinearGroup I ℝ where
  toFun g := ⟨longRootChange * longRootHyperbolic g * longRootChangeInv, by
    have h := congrArg Matrix.det longRootChange_mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul, longRootHyperbolic_det, mul_one, h]⟩
  map_one' := by
    apply Subtype.ext
    change longRootChange * longRootHyperbolic 1 * longRootChangeInv = 1
    rw [longRootHyperbolic_one, mul_one, longRootChange_mul_inv]
  map_mul' g h := by
    apply Subtype.ext
    change longRootChange * longRootHyperbolic (g * h) * longRootChangeInv =
      (longRootChange * longRootHyperbolic g * longRootChangeInv) *
        (longRootChange * longRootHyperbolic h * longRootChangeInv)
    simp only [longRootHyperbolic_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc longRootChangeInv longRootChange, longRootChange_inv_mul, one_mul]

/-- The split long-root inclusion preserves the definite-coordinate
form of signature $(2,2)$.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootSL2_preserves_form (g : RealCoveringGroup.RealSL 2) :
    (orthogonalLongRootSL2 g).valᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
      (orthogonalLongRootSL2 g).val = LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ := by
  let D := longRootHyperbolic g
  change (longRootChange * D * longRootChangeInv)ᵀ *
    LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
    (longRootChange * D * longRootChangeInv) = _
  calc
    _ = longRootChangeInvᵀ *
        (Dᵀ * (longRootChangeᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ *
          longRootChange) * D) * longRootChangeInv := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [longRootChange_form, Matrix.mul_smul, Matrix.smul_mul,
        longRootHyperbolic_preserves_form, longRootChangeInv_form]

private theorem orthogonalLongRootSL2_blocks (g : RealCoveringGroup.RealSL 2) :
    (orthogonalLongRootSL2 g).val =
      let a := (1 / 2 : ℝ) • (g.val + (g⁻¹).valᵀ)
      let b := (1 / 2 : ℝ) • (g.val - (g⁻¹).valᵀ)
      Matrix.fromBlocks a b b a := by
  change longRootChange * longRootHyperbolic g * longRootChangeInv = _
  simp [longRootChange, longRootChangeInv, longRootHyperbolic,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, sub_eq_add_neg]

/-- The matrix entries of the long difference-root inclusion are continuous.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem continuous_orthogonalLongRootSL2_matrix :
    Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ (orthogonalLongRootSL2 g).val) := by
  have h : Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ g.val) := continuous_subtype_val
  have hi := (h.comp continuous_inv).matrix_transpose
  change Continuous (fun g ↦ longRootChange * longRootHyperbolic g * longRootChangeInv)
  exact (continuous_const.matrix_mul
    (h.matrix_fromBlocks continuous_const continuous_const hi)).matrix_mul continuous_const

/-- Transposition intertwines the long difference-root inclusion
in definite coordinates.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootSL2_transpose (g : RealCoveringGroup.RealSL 2) :
    orthogonalLongRootSL2 (Matrix.SpecialLinearGroup.transpose g) =
      Matrix.SpecialLinearGroup.transpose (orthogonalLongRootSL2 g) := by
  apply Subtype.ext
  change (orthogonalLongRootSL2 (Matrix.SpecialLinearGroup.transpose g)).val =
    (orthogonalLongRootSL2 g).valᵀ
  have h : ((Matrix.SpecialLinearGroup.transpose g)⁻¹).valᵀ = (g⁻¹).val := by
    change (Matrix.adjugate g.valᵀ)ᵀ = Matrix.adjugate g.val
    rw [← Matrix.adjugate_transpose, Matrix.transpose_transpose]
  rw [orthogonalLongRootSL2_blocks, orthogonalLongRootSL2_blocks]
  simp only [h, Matrix.transpose_transpose, Matrix.fromBlocks_transpose,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub]
  rfl

private theorem sl2Rotation_inverse_transpose (t : ℝ) :
    ((sl2Rotation t)⁻¹).valᵀ = (sl2Rotation t).val := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Rotation]

/-- A long difference-root rotation acts by the same rank-one
rotation in both definite two-dimensional factors.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootSL2_rotation (t : ℝ) :
    (orthogonalLongRootSL2 (sl2Rotation t)).val =
      Matrix.fromBlocks (sl2Rotation t).val 0 0 (sl2Rotation t).val := by
  rw [orthogonalLongRootSL2_blocks, sl2Rotation_inverse_transpose]
  dsimp only
  rw [← two_smul ℝ, smul_smul]
  norm_num

private theorem sl2Diagonal_matrix (t : ℝ) :
    (sl2Diagonal t).val = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  rw [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe', Real.exp_neg]

/-- On the two paired planes the split diagonal acts by the
hyperbolic parameters $t$ and $-t$, respectively.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootSL2_diagonal (t : ℝ) :
    (orthogonalLongRootSL2 (sl2Diagonal t)).val =
      Matrix.fromBlocks (Matrix.diagonal ![Real.cosh t, Real.cosh t])
        (Matrix.diagonal ![Real.sinh t, -Real.sinh t])
        (Matrix.diagonal ![Real.sinh t, -Real.sinh t])
        (Matrix.diagonal ![Real.cosh t, Real.cosh t]) := by
  rw [orthogonalLongRootSL2_blocks, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    sl2Diagonal_matrix]
  dsimp only
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The paired Cartan matrix with hyperbolic parameters $x,y$ in
signature $(2,2)$.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalLongSplitCartan (x y : ℝ) : M :=
  let A := Matrix.diagonal ![Real.cosh x, Real.cosh y]
  let B := Matrix.diagonal ![Real.sinh x, Real.sinh y]
  Matrix.fromBlocks A B B A

private theorem longRootChange_conj_mul (A B : M) :
    (longRootChange * A * longRootChangeInv) * (longRootChange * B * longRootChangeInv) =
      longRootChange * (A * B) * longRootChangeInv := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc longRootChangeInv longRootChange, longRootChange_inv_mul, one_mul]

private theorem sl2Unipotent_val (u : ℝ) :
    (sl2Unipotent u).val = !![1, u; 0, 1] := by
  rw [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private theorem sl2Unipotent_dual (u : ℝ) :
    ((sl2Unipotent u)⁻¹).valᵀ = !![1, 0; -u, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sl2Unipotent_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The split Cartan acts on the upper unipotent subgroup of the long
difference-root inclusion by the character $e^{x-y}$.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootSL2_cartan_mul_unipotent (x y u : ℝ) :
    orthogonalLongSplitCartan x y * (orthogonalLongRootSL2 (sl2Unipotent u)).val =
      (orthogonalLongRootSL2 (sl2Unipotent (Real.exp (x - y) * u))).val *
        orthogonalLongSplitCartan x y := by
  let D := Matrix.diagonal ![Real.exp x, Real.exp y]
  let D' := Matrix.diagonal ![Real.exp (-x), Real.exp (-y)]
  let C := Matrix.fromBlocks D 0 0 D'
  have hC : orthogonalLongSplitCartan x y = longRootChange * C * longRootChangeInv := by
    dsimp [orthogonalLongSplitCartan, C, longRootChange, longRootChangeInv]
    simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [D, D', Real.cosh_eq, Real.sinh_eq] <;> ring
  let v := Real.exp (x - y) * u
  have hx : Real.exp x = Real.exp (x - y) * Real.exp y := by
    rw [← Real.exp_add, sub_add_cancel]
  have hy : Real.exp (-y) = Real.exp (x - y) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ : D * (sl2Unipotent u).val = (sl2Unipotent v).val * D := by
    rw [sl2Unipotent_val, sl2Unipotent_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, v, Matrix.diagonal_mul, Matrix.mul_diagonal]
    linear_combination u * hx
  have h₂ : D' * ((sl2Unipotent u)⁻¹).valᵀ = ((sl2Unipotent v)⁻¹).valᵀ * D' := by
    rw [sl2Unipotent_dual, sl2Unipotent_dual]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D', v, Matrix.diagonal_mul, Matrix.mul_diagonal]
    linear_combination u * hy
  have h : C * longRootHyperbolic (sl2Unipotent u) = longRootHyperbolic (sl2Unipotent v) * C := by
    simp [C, longRootHyperbolic, Matrix.fromBlocks_multiply, h₁, h₂,
      -Matrix.SpecialLinearGroup.coe_inv]
  rw [hC]
  change (longRootChange * C * longRootChangeInv) *
    (longRootChange * longRootHyperbolic (sl2Unipotent u) * longRootChangeInv) =
    (longRootChange * longRootHyperbolic (sl2Unipotent v) * longRootChangeInv) *
    (longRootChange * C * longRootChangeInv)
  rw [longRootChange_conj_mul, longRootChange_conj_mul, h]

/-- Conjugation by the rank-one split diagonal acts on the upper
unipotent parameter by the positive root character.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem sl2Diagonal_mul_unipotent (x u : ℝ) :
    sl2Diagonal x * sl2Unipotent u =
      sl2Unipotent (Real.exp (2 * x) * u) * sl2Diagonal x := by
  apply Subtype.ext
  change (sl2Diagonal x).val * (sl2Unipotent u).val =
    (sl2Unipotent (Real.exp (2 * x) * u)).val * (sl2Diagonal x).val
  rw [sl2Diagonal_matrix, sl2Unipotent_val, sl2Unipotent_val]
  have hx : Real.exp x = Real.exp (2 * x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination u * hx

end Langlands.RealCoveringGroups
