import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.NormNum

/-! # Diagonal Cartan subalgebras of matrix Lie algebras -/

noncomputable section

open Matrix

namespace Langlands
attribute [local instance] LieRing.ofAssociativeRing

theorem diagonal_lie_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (h : ι → R) (X : Matrix ι ι R) (i j : ι) :
    ⁅Matrix.diagonal h, X⁆ i j = (h i - h j) * X i j := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    sub_mul, mul_comm (X i j) (h j)]

/-- The weights of the diagonal elements $(h,-h)$ on the two isotropic summands. -/
def signedDiagonalCoordinate {ι : Type*} (h : ι → ℝ) : ι ⊕ ι → ℝ
  | .inl i => h i
  | .inr i => -h i

theorem signedDiagonalCoordinate_separates {ι : Type*} [DecidableEq ι]
    (i j : ι ⊕ ι) (hij : i ≠ j) :
    ∃ h : ι → ℝ, signedDiagonalCoordinate h i ≠ signedDiagonalCoordinate h j := by
  rcases i with i | i <;> rcases j with j | j
  · have h : i ≠ j := fun e ↦ hij (congrArg Sum.inl e)
    exact ⟨Pi.single i 1, by simp [signedDiagonalCoordinate, h.symm]⟩
  · exact ⟨fun _ ↦ 1, by norm_num [signedDiagonalCoordinate]⟩
  · exact ⟨fun _ ↦ 1, by norm_num [signedDiagonalCoordinate]⟩
  · have h : i ≠ j := fun e ↦ hij (congrArg Sum.inr e)
    exact ⟨Pi.single i 1, by simp [signedDiagonalCoordinate, h.symm]⟩

variable {J : Type*} [Fintype J] [DecidableEq J] (L : LieSubalgebra ℝ (Matrix J J ℝ))

/-- The Lie subalgebra of diagonal elements of $L$. -/
def diagonalPart : LieSubalgebra ℝ L where
  carrier := {X | (X : Matrix J J ℝ).IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun t _ hX ↦ hX.smul t
  lie_mem' := fun {X Y} hX hY ↦ by
    change ((X : Matrix J J ℝ) * Y.val - Y.val * X.val).IsDiag
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

/-- If a family of diagonal elements of $L$ separates the coordinate lines, then
the diagonal subalgebra is a Cartan subalgebra of $L$. -/
theorem isCartanSubalgebra_diagonalPart {V : Type*} (w : V → J → ℝ)
    (hw : ∀ v, diagonal (w v) ∈ L)
    (hsep : ∀ i j, i ≠ j → ∃ v, w v i ≠ w v j) :
    (diagonalPart L).IsCartanSubalgebra := by
  let a := diagonalPart L
  let : IsLieAbelian a := ⟨by
    intro X Y
    apply Subtype.ext
    apply Subtype.ext
    have hX : X.val.val.IsDiag := X.property
    have hY : Y.val.val.IsDiag := Y.property
    change X.val.val * Y.val.val - Y.val.val * X.val.val = 0
    rw [← hX.diagonal_diag, ← hY.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm, sub_self]⟩
  refine ⟨inferInstance, le_antisymm ?_ a.le_normalizer⟩
  intro X hX i j hij
  obtain ⟨v, hv⟩ := hsep i j hij
  let H : L := ⟨diagonal (w v), hw v⟩
  have hH : H ∈ a := Matrix.isDiag_diagonal _
  have hHX : (⁅H, X⁆ : L).val.IsDiag := (a.mem_normalizer_iff' X).mp hX H hH
  have hz := hHX hij
  change ⁅diagonal (w v), X.val⁆ i j = 0 at hz
  rw [diagonal_lie_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

end Langlands
