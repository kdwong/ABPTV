import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockParabolicRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviTopology
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # Conjugation on the rectangular unipotent radical -/

noncomputable section

open Matrix Module
open scoped Kronecker

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

local notation "R" => Matrix A D ℝ

/-- The two invertible diagonal blocks act on the rectangular matrix
space by multiplication on the left and inverse multiplication on the right.

Blueprint: unitary_shimura.type_a_two_block_radical_conjugation
-/
def typeATwoBlockRadicalLinearEquiv (a : GL A ℝ) (d : GL D ℝ) : R ≃ₗ[ℝ] R :=
  { (mulRightLinearMap A ℝ d.inv).comp (mulLeftLinearMap D ℝ a.val) with
    invFun := fun X ↦ a.inv * X * d.val
    left_inv := fun X ↦ by
      change a.inv * (a.val * X * d.inv) * d.val = X
      rw [← Matrix.mul_assoc a.inv _ d.inv, ← Matrix.mul_assoc a.inv a.val,
        Units.inv_val, Matrix.one_mul, Matrix.mul_assoc X d.inv, Units.inv_val, Matrix.mul_one]
    right_inv := fun X ↦ by
      change a.val * (a.inv * X * d.val) * d.inv = X
      rw [← Matrix.mul_assoc a.val _ d.val, ← Matrix.mul_assoc a.val a.inv,
        Units.val_inv, Matrix.one_mul, Matrix.mul_assoc X d.val, Units.val_inv, Matrix.mul_one] }

@[simp] theorem typeATwoBlockRadicalLinearEquiv_apply (a : GL A ℝ) (d : GL D ℝ) (X : R) :
    typeATwoBlockRadicalLinearEquiv a d X = a.val * X * d.inv := rfl

/-- The determinant of the rectangular conjugation action is the
product of the two block determinants with the complementary exponents.

Blueprint: unitary_shimura.type_a_two_block_radical_conjugation
-/
theorem det_typeATwoBlockRadicalLinearEquiv (a : GL A ℝ) (d : GL D ℝ) :
    LinearMap.det (typeATwoBlockRadicalLinearEquiv a d).toLinearMap =
      a.val.det ^ Fintype.card D * d.inv.det ^ Fintype.card A := by
  let b := Matrix.stdBasis ℝ A D
  have hb (X : R) (i : A) (j : D) : b.repr X (i,j) = X i j := by
    simp [b, Matrix.stdBasis, Pi.basisFun_repr]
  have h : (typeATwoBlockRadicalLinearEquiv a d).toLinearMap.toMatrix b b =
      a.val ⊗ₖ d.invᵀ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [LinearMap.toMatrix_apply, hb]
    change typeATwoBlockRadicalLinearEquiv a d (Matrix.stdBasis ℝ A D (k,l)) i j = _
    rw [Matrix.stdBasis_eq_single, typeATwoBlockRadicalLinearEquiv_apply,
      Matrix.mul_assoc a.val, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i' _ hi'
      rw [Matrix.single_mul_apply_of_ne 1 k l i' j hi' d.inv, mul_zero]
    · simp
  rw [← LinearMap.det_toMatrix b, h, Matrix.det_kronecker, Matrix.det_transpose]

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]

/-- The rectangular action agrees with conjugation in the original parabolic.

Blueprint: unitary_shimura.type_a_two_block_radical_conjugation
-/
theorem typeATwoBlockRadicalLinearEquiv_mul (e : J ≃ A ⊕ D)
    (a : GL A ℝ) (d : GL D ℝ) (X : Multiplicative R) :
    let s : L[e] →* P[e] := Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)
    let l := s (typeATwoBlockLeviMulEquiv e (a,d))
    l * (typeATwoBlockParabolicRadicalEquiv e X).val =
      (typeATwoBlockParabolicRadicalEquiv e
        (Multiplicative.ofAdd (typeATwoBlockRadicalLinearEquiv a d X.toAdd))).val * l := by
  intro s l
  apply Subtype.ext
  apply Units.ext
  change l.val.val * (typeATwoBlockParabolicRadicalEquiv e X).val.val.val =
    (typeATwoBlockParabolicRadicalEquiv e
      (Multiplicative.ofAdd (typeATwoBlockRadicalLinearEquiv a d X.toAdd))).val.val.val * l.val.val
  have hl : l.val.val =
      (Matrix.fromBlocks a.val 0 0 d.val).submatrix e e :=
    typeATwoBlockLeviMulEquiv_matrix e (a,d)
  simp only [hl, typeATwoBlockParabolicRadicalEquiv_matrix, toAdd_ofAdd,
    typeATwoBlockRadicalLinearEquiv_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc (a.val * X.toAdd), Units.inv_val, Matrix.mul_one]

end Langlands.RealCoveringGroups
