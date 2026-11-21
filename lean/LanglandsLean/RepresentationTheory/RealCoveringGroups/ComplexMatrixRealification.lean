import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.Complex.Basic

/-! # Realification of complex matrices

Home node: unitary_shimura.symplectic_orthogonal_complex_action.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "C" => Matrix ι ι ℂ
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

/-- The real algebra homomorphism that sends the complex matrix with real and
imaginary parts $A,B$ to the real block matrix with rows $(A,-B)$ and $(B,A)$.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
def complexMatrixRealification : C →ₐ[ℝ] R where
  toFun X := fromBlocks (X.map Complex.re) (-(X.map Complex.im))
    (X.map Complex.im) (X.map Complex.re)
  map_zero' := by
    ext (i | i) (j | j) <;> simp
  map_one' := by
    have hre : (1 : C).map Complex.re = 1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    have him : (1 : C).map Complex.im = 0 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [hre, him, neg_zero, fromBlocks_one]
  map_add' X Y := by
    have hre : (X + Y).map Complex.re = X.map Complex.re + Y.map Complex.re := by
      ext i j
      simp
    have him : (X + Y).map Complex.im = X.map Complex.im + Y.map Complex.im := by
      ext i j
      simp
    rw [hre, him, neg_add, fromBlocks_add]
  map_mul' X Y := by
    have hre : (X * Y).map Complex.re = X.map Complex.re * Y.map Complex.re -
        X.map Complex.im * Y.map Complex.im := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply]
      change Complex.reAddGroupHom (∑ k, X i k * Y k j) = _
      simp only [map_sum, Complex.coe_reAddGroupHom, Complex.mul_re, Finset.sum_sub_distrib]
    have him : (X * Y).map Complex.im = X.map Complex.im * Y.map Complex.re +
        X.map Complex.re * Y.map Complex.im := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
      change Complex.imAddGroupHom (∑ k, X i k * Y k j) = _
      simp only [map_sum, Complex.coe_imAddGroupHom, Complex.mul_im, Finset.sum_add_distrib]
      exact add_comm _ _
    rw [hre, him, fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  commutes' r := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;>
      simp [Matrix.algebraMap_matrix_apply, h]

/-- Conjugate transpose becomes real transpose under realification.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem complexMatrixRealification_star (X : C) :
    complexMatrixRealification (star X) = (complexMatrixRealification X)ᵀ := by
  ext (i | i) (j | j) <;> simp [complexMatrixRealification, Matrix.star_apply]

/-- Realification is injective, as its first column of blocks recovers the
real and imaginary parts.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem complexMatrixRealification_injective :
    Function.Injective (complexMatrixRealification (ι := ι)) := by
  intro X Y h
  apply Matrix.ext
  intro i j
  exact Complex.ext
    (congrArg (fun Z : R ↦ Z (.inl i) (.inl j)) h)
    (congrArg (fun Z : R ↦ Z (.inr i) (.inl j)) h)

/-- A realified complex matrix commutes with the standard symplectic matrix.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem complexMatrixRealification_commute_J (X : C) :
    Commute (complexMatrixRealification X) (Matrix.J ι ℝ) := by
  rw [Commute, SemiconjBy, show Matrix.J ι ℝ = fromBlocks 0 (-1) 1 0 from rfl]
  change fromBlocks (X.map Complex.re) (-(X.map Complex.im)) (X.map Complex.im)
    (X.map Complex.re) * _ = _ * fromBlocks (X.map Complex.re) (-(X.map Complex.im))
    (X.map Complex.im) (X.map Complex.re)
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp

end Langlands.RealCoveringGroups
