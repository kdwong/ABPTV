import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixCartan
import Mathlib.Analysis.Real.Sqrt

/-!
# The Cartan involution of the split odd orthogonal algebra

Interchanging the coordinates of each hyperbolic pair negates the diagonal
split Cartan. Rescaling the coordinates by the square roots of the entries
of the defining form identifies this involution with negative transpose.
-/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "J" => Unit ⊕ (ι ⊕ ι)
local notation "Mat" => Matrix J J ℝ
local notation "𝔟" => typeB ι ℝ

attribute [local instance] LieRing.ofAssociativeRing

private def typeBMatrixOppositeEquiv : J ≃ J :=
  Function.Involutive.toPerm typeBMatrixOpposite typeBMatrixOpposite_opposite

private def typeBMatrixOppositeLieEquiv : Mat ≃ₗ⁅ℝ⁆ Mat :=
  Matrix.reindexLieEquiv typeBMatrixOppositeEquiv

private theorem typeBMatrixOppositeLieEquiv_apply (X : Mat) (i j : J) :
    typeBMatrixOppositeLieEquiv X i j = X (typeBMatrixOpposite i) (typeBMatrixOpposite j) :=
  rfl

private theorem typeBMatrixOppositeLieEquiv_mem (X : 𝔟) :
    typeBMatrixOppositeLieEquiv (X : Mat) ∈ 𝔟 := by
  rw [mem_typeB_iff_opposite_entries]
  intro i j
  simpa only [typeBMatrixOppositeLieEquiv_apply, typeBMatrixOpposite_opposite,
    typeBMatrixWeight_opposite] using
    (mem_typeB_iff_opposite_entries (X : Mat)).mp X.property
      (typeBMatrixOpposite i) (typeBMatrixOpposite j)

/-- The involution interchanges the coordinates in each hyperbolic pair. -/
def typeBMatrixInvolution : 𝔟 ≃ₗ⁅ℝ⁆ 𝔟 where
  toFun X := ⟨typeBMatrixOppositeLieEquiv (X : Mat), typeBMatrixOppositeLieEquiv_mem X⟩
  invFun X := ⟨typeBMatrixOppositeLieEquiv (X : Mat), typeBMatrixOppositeLieEquiv_mem X⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [typeBMatrixOppositeLieEquiv_apply, typeBMatrixOpposite_opposite]
  right_inv X := by
    apply Subtype.ext
    ext i j
    simp only [typeBMatrixOppositeLieEquiv_apply, typeBMatrixOpposite_opposite]
  map_add' X Y := Subtype.ext (typeBMatrixOppositeLieEquiv.map_add (X : Mat) (Y : Mat))
  map_smul' c X := Subtype.ext (typeBMatrixOppositeLieEquiv.map_smul c (X : Mat))
  map_lie' {X Y} := Subtype.ext (typeBMatrixOppositeLieEquiv.map_lie (X : Mat) (Y : Mat))

theorem typeBMatrixInvolution_involutive :
    Function.Involutive (typeBMatrixInvolution (ι := ι)) :=
  typeBMatrixInvolution.left_inv

/-- The involution is minus the identity on the diagonal split Cartan.

Blueprint: classical_and_exceptional_groups.type_b_matrix_involution
-/
theorem typeBMatrixInvolution_apply_diagonal (X : typeBDiagonalCartan (ι := ι)) :
    typeBMatrixInvolution (X : 𝔟) = -(X : 𝔟) := by
  apply Subtype.ext
  change typeBMatrixOppositeLieEquiv ((X : 𝔟) : Mat) = -((X : 𝔟) : Mat)
  rw [typeB_diagonal_eq (X : 𝔟) X.property]
  ext i j
  have hd (h : ι → ℝ) (k : J) :
      typeBDiagonalCoordinate h (typeBMatrixOpposite k) = -typeBDiagonalCoordinate h k := by
    rcases k with u | k | k <;> simp [typeBDiagonalCoordinate, typeBMatrixOpposite]
  have ho : Function.Involutive (@typeBMatrixOpposite ι) := typeBMatrixOpposite_opposite
  simp only [typeBMatrixOppositeLieEquiv_apply, Matrix.neg_apply, Matrix.diagonal_apply,
    ho.injective.eq_iff, hd]
  split <;> simp

private def typeBMatrixScale (i : J) : ℝ := Real.sqrt (typeBMatrixWeight i)

omit [Fintype ι] [DecidableEq ι] in
private theorem typeBMatrixScale_pos (i : J) : 0 < typeBMatrixScale i := by
  cases i <;> simp [typeBMatrixScale, typeBMatrixWeight]

omit [Fintype ι] [DecidableEq ι] in
private theorem typeBMatrixScale_sq (i : J) :
    typeBMatrixScale i ^ 2 = typeBMatrixWeight i := by
  apply Real.sq_sqrt
  cases i <;> norm_num [typeBMatrixWeight]

private def typeBRescaleMatrix (X : Mat) : Mat :=
  fun i j ↦ (typeBMatrixScale i / typeBMatrixScale j) * X i j

omit [DecidableEq ι] in
private theorem typeBRescaleMatrix_mul (X Y : Mat) :
    typeBRescaleMatrix (X * Y) = typeBRescaleMatrix X * typeBRescaleMatrix Y := by
  ext i j
  simp only [typeBRescaleMatrix, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [(typeBMatrixScale_pos k).ne', (typeBMatrixScale_pos j).ne']

/-- Rescale each basis vector by the inverse square root of the form entry
pairing it with its opposite. -/
def typeBMatrixFaithfulLieHom : 𝔟 →ₗ⁅ℝ⁆ Mat where
  toFun X := typeBRescaleMatrix (X : Mat)
  map_add' X Y := by
    ext i j
    change _ * ((X : Mat) i j + (Y : Mat) i j) = _
    exact mul_add _ _ _
  map_smul' c X := by
    ext i j
    change _ * (c * (X : Mat) i j) = c * (_ * (X : Mat) i j)
    ring
  map_lie' {X Y} := by
    change typeBRescaleMatrix ((X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat)) =
      typeBRescaleMatrix (X : Mat) * typeBRescaleMatrix (Y : Mat) -
        typeBRescaleMatrix (Y : Mat) * typeBRescaleMatrix (X : Mat)
    rw [← typeBRescaleMatrix_mul, ← typeBRescaleMatrix_mul]
    ext i j
    exact mul_sub _ _ _

theorem typeBMatrixFaithfulLieHom_injective :
    Function.Injective (typeBMatrixFaithfulLieHom (ι := ι)) := by
  intro X Y h
  apply Subtype.ext
  ext i j
  exact mul_left_cancel₀ (div_ne_zero (typeBMatrixScale_pos i).ne'
    (typeBMatrixScale_pos j).ne') (congrArg (fun A : Mat ↦ A i j) h)

/-- The involution acts by negative transpose in the rescaled representation.

Blueprint: classical_and_exceptional_groups.type_b_matrix_involution
-/
theorem typeBMatrixFaithfulLieHom_involution (X : 𝔟) :
    typeBMatrixFaithfulLieHom (typeBMatrixInvolution X) = -(typeBMatrixFaithfulLieHom X)ᵀ := by
  ext i j
  change (typeBMatrixScale i / typeBMatrixScale j) *
      (X : Mat) (typeBMatrixOpposite i) (typeBMatrixOpposite j) =
    -((typeBMatrixScale j / typeBMatrixScale i) * (X : Mat) j i)
  have h := (mem_typeB_iff_opposite_entries (X : Mat)).mp X.property j i
  rw [← typeBMatrixScale_sq i, ← typeBMatrixScale_sq j] at h
  field_simp [(typeBMatrixScale_pos i).ne', (typeBMatrixScale_pos j).ne']
  linear_combination h

end Langlands.ClassicalAndExceptionalGroups
