import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.NormNum

/-! # Diagonal symplectic matrices and their universal centralizer -/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

/-- The weights of the diagonal torus on the two blocks of the standard representation. -/
def symplecticDiagonalWeight (r : ℕ) : Fin r ⊕ Fin r → (Fin r → ℤ) :=
  Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ -Pi.single i 1)

theorem injective_symplecticDiagonalWeight (r : ℕ) :
    Function.Injective (symplecticDiagonalWeight r) := by
  rintro (i | i) (j | j) h
  · congr 1
    by_contra hij
    have he := congrFun h i
    simp [symplecticDiagonalWeight, Ne.symm hij] at he
  · have he := congrFun h i
    by_cases hij : i = j
    · subst j
      norm_num [symplecticDiagonalWeight, Pi.single_apply] at he
    · simp [symplecticDiagonalWeight, Ne.symm hij] at he
  · have he := congrFun h j
    by_cases hij : i = j
    · subst j
      norm_num [symplecticDiagonalWeight, Pi.single_apply] at he
    · simp [symplecticDiagonalWeight, hij] at he
  · congr 1
    by_contra hij
    have he := congrFun h i
    simp [symplecticDiagonalWeight, Ne.symm hij] at he

variable {A : Type*} [CommRing A] {r : ℕ}

local notation "Mat" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) A
local notation "Lattice" => Fin r → ℤ

/-- The diagonal matrix with the given units and their inverses in the two blocks. -/
def symplecticDiagonalMatrix (d : Fin r → Aˣ) : Mat :=
  diagonal (Sum.elim (fun i ↦ (d i : A)) (fun i ↦ ((d i)⁻¹ : Aˣ).val))

theorem symplecticDiagonalMatrix_mem (d : Fin r → Aˣ) :
    symplecticDiagonalMatrix d ∈ Matrix.symplecticGroup (Fin r) A := by
  rw [symplecticDiagonalMatrix, ← Matrix.fromBlocks_diagonal]
  apply SymplecticGroup.fromBlocks_mem_iff.mpr
  simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one, Units.mul_inv]

/-- The universal diagonal torus point in the standard representation. -/
def symplecticUniversalDiagonal (A : Type*) [CommRing A] (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (AddMonoidAlgebra A (Fin r → ℤ)) :=
  diagonal (fun i ↦ AddMonoidAlgebra.single (symplecticDiagonalWeight r i) 1)

theorem symplecticUniversalDiagonal_mem (A : Type*) [CommRing A] (r : ℕ) :
    symplecticUniversalDiagonal A r ∈ Matrix.symplecticGroup (Fin r)
      (AddMonoidAlgebra A (Fin r → ℤ)) := by
  let d (i : Fin r) : (AddMonoidAlgebra A (Fin r → ℤ))ˣ :=
    ⟨AddMonoidAlgebra.single (Pi.single i 1) 1,
      AddMonoidAlgebra.single (-(Pi.single i 1)) 1,
      by simp [AddMonoidAlgebra.one_def], by simp [AddMonoidAlgebra.one_def]⟩
  have hd : symplecticDiagonalMatrix d = symplecticUniversalDiagonal A r := by
    unfold symplecticDiagonalMatrix symplecticUniversalDiagonal
    congr 1
    funext i
    cases i <;> rfl
  rw [← hd]
  exact symplecticDiagonalMatrix_mem d

/-- A matrix commutes with the universal diagonal torus point precisely
when it is diagonal.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_centralizer
-/
theorem commute_symplecticUniversalDiagonal_iff (g : Mat) :
    Commute (g.map (algebraMap A (AddMonoidAlgebra A Lattice)))
      (symplecticUniversalDiagonal A r) ↔ g.IsDiag := by
  let B := AddMonoidAlgebra A Lattice
  let d (i : Fin r ⊕ Fin r) : B := AddMonoidAlgebra.single (symplecticDiagonalWeight r i) 1
  let f := algebraMap A B
  have hsingle (a : A) (w : Lattice) : f a * AddMonoidAlgebra.single w 1 =
      AddMonoidAlgebra.single w a := by
    change algebraMap A B a * _ = _
    rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change Commute (g.map f) (diagonal d) ↔ g.IsDiag
  constructor
  · intro h i j hij
    have he := congrArg (fun m : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) B ↦ m i j) h.eq
    rw [mul_diagonal, diagonal_mul, Matrix.map_apply, mul_comm (d i)] at he
    change f (g i j) * AddMonoidAlgebra.single (symplecticDiagonalWeight r j) 1 =
      f (g i j) * AddMonoidAlgebra.single (symplecticDiagonalWeight r i) 1 at he
    rw [hsingle, hsingle] at he
    have hw := (injective_symplecticDiagonalWeight r).ne (Ne.symm hij)
    have hc := congrArg (fun z : B ↦ z.coeff (symplecticDiagonalWeight r i)) he
    classical
    simpa [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hw] using hc.symm
  · intro h
    apply Matrix.ext
    intro i j
    rw [mul_diagonal, diagonal_mul, Matrix.map_apply]
    by_cases hij : i = j
    · subst j
      exact mul_comm _ _
    · rw [h hij, map_zero, zero_mul, mul_zero]

/-- A diagonal symplectic matrix has pairwise inverse entries in its two blocks.

Blueprint: classical_and_exceptional_groups.symplectic_diagonal_centralizer
-/
theorem exists_symplecticDiagonalMatrix_iff (g : Mat) (hg : g ∈ Matrix.symplecticGroup (Fin r) A) :
    (∃ d : Fin r → Aˣ, symplecticDiagonalMatrix d = g) ↔ g.IsDiag := by
  constructor
  · rintro ⟨d, rfl⟩
    exact Matrix.isDiag_diagonal _
  · intro h
    have hd := (Matrix.isDiag_iff_diagonal_diag g).mp h
    let a (i : Fin r) := g (Sum.inl i) (Sum.inl i)
    let b (i : Fin r) := g (Sum.inr i) (Sum.inr i)
    have he : fromBlocks (diagonal a) 0 0 (diagonal b) = g := by
      rw [Matrix.fromBlocks_diagonal, ← hd]
      congr 1
      funext i
      cases i <;> rfl
    have hh := (SymplecticGroup.fromBlocks_mem_iff.mp (he.symm ▸ hg)).2.2
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.transpose_zero,
      Matrix.zero_mul, sub_zero] at hh
    have hab (i : Fin r) : a i * b i = 1 := by
      have hi := congrArg (fun m : Matrix (Fin r) (Fin r) A ↦ m i i) hh
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hi
    let d (i : Fin r) : Aˣ := ⟨a i, b i, hab i, by rw [mul_comm]; exact hab i⟩
    exact ⟨d, (Matrix.fromBlocks_diagonal a b).symm.trans he⟩

end Langlands.ClassicalAndExceptionalGroups
