import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCorootSigns
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The compact diagonal Cartan of the real symplectic matrix group

The home node is `unitary_shimura.symplectic_compact_cartan`, in
`RepresentationTheory.RealCoveringGroups`. The standard split Cartan consists
of diagonal symplectic matrices; its intersection with the standard orthogonal
compact group is identified with the existing evaluation of integral
cocharacters at minus one.

This is an equality for the actual symplectic matrices. It does not identify
the projected center of a covering Cartan with that compact diagonal Cartan,
nor identify nonmetaplectic root endpoints or exclude the covering involution.

## Conversion glossary

`Multiplicative (ι → ℤ)` is the existing multiplicative view of the additive
integer cocharacter lattice, used by `symplecticCorootSigns`.
-/

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation at minus one has the literal two diagonal sign blocks. -/
theorem symplecticCorootSigns_coe (x : ι → ℤ) :
    ((symplecticCorootSigns (Multiplicative.ofAdd x) : symplecticGroup ι ℝ) :
      Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      fromBlocks (diagonal (fun i ↦ (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ))) 0 0
        (diagonal (fun i ↦ (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ))) := rfl

/-- A real symplectic matrix belongs to the compact part of the standard
split diagonal Cartan exactly when it is an integral cocharacter evaluated
at minus one.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem mem_range_symplecticCorootSigns_iff (g : symplecticGroup ι ℝ) :
    g ∈ (symplecticCorootSigns (ι := ι)).range ↔
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).IsDiag ∧
        (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
          (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ = 1 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    rw [show x = Multiplicative.ofAdd x.toAdd from rfl, symplecticCorootSigns_coe]
    let d : ι → ℝ := fun i ↦ (((-1 : ℝˣ) ^ x.toAdd i : ℝˣ) : ℝ)
    have hd : diagonal d * diagonal d = 1 := by
      rw [diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      change (((-1 : ℝˣ) ^ x.toAdd i : ℝˣ) : ℝ) *
        (((-1 : ℝˣ) ^ x.toAdd i : ℝˣ) : ℝ) = 1
      have h : (-1 : ℝˣ) ^ (2 : ℤ) = 1 := by
        apply Units.ext
        norm_num
      rw [← Units.val_mul, ← zpow_add, ← two_mul, zpow_mul, h, one_zpow]
      rfl
    refine ⟨(isDiag_diagonal d).fromBlocks (isDiag_diagonal d), ?_⟩
    change fromBlocks (diagonal d) 0 0 (diagonal d) *
      (fromBlocks (diagonal d) 0 0 (diagonal d))ᵀ = 1
    rw [fromBlocks_transpose, diagonal_transpose, fromBlocks_multiply]
    simp [hd, fromBlocks_one]
  · rintro ⟨hdiag, horth⟩
    let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := g
    let d : ι ⊕ ι → ℝ := Matrix.diag A
    have hA : A = diagonal d := hdiag.diagonal_diag.symm
    have hsq (i : ι ⊕ ι) : d i ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M i i) horth
      change (A * Aᵀ) i i = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i i at h
      rw [hA, diagonal_transpose, diagonal_mul_diagonal] at h
      simpa [pow_two] using h
    have hpair (i : ι) : d (Sum.inr i) * d (Sum.inl i) = 1 := by
      have h := SymplecticGroup.mem_iff.mp g.property
      change A * Matrix.J ι ℝ * Aᵀ = Matrix.J ι ℝ at h
      rw [hA, diagonal_transpose] at h
      have he := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦
        M (Sum.inr i) (Sum.inl i)) h
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.J] using he
    have hsame (i : ι) : d (Sum.inr i) = d (Sum.inl i) := by
      calc
        d (Sum.inr i) = d (Sum.inr i) * (d (Sum.inl i) * d (Sum.inl i)) := by
          rw [← pow_two, hsq, mul_one]
        _ = (d (Sum.inr i) * d (Sum.inl i)) * d (Sum.inl i) :=
          (mul_assoc _ _ _).symm
        _ = d (Sum.inl i) := by rw [hpair, one_mul]
    let x : ι → ℤ := fun i ↦ if d (Sum.inl i) = 1 then 0 else 1
    have hx (i : ι) : (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ) = d (Sum.inl i) := by
      rcases sq_eq_one_iff.mp (hsq (Sum.inl i)) with h | h
      · norm_num [x, h]
      · norm_num [x, h]
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    apply Subtype.ext
    rw [symplecticCorootSigns_coe]
    change fromBlocks _ _ _ _ = A
    rw [hA, fromBlocks_diagonal]
    congr 1
    funext i
    cases i with
    | inl i => exact hx i
    | inr i => exact (hx i).trans (hsame i).symm

end Langlands.RealCoveringGroups



