import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The center of the real symplectic group

The center is computed in Mathlib's real symplectic matrix group using
the upper and lower unipotent elements with symmetric off-diagonal block.
-/

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def symplecticUpper (S : Matrix ι ι ℝ) (hS : Sᵀ = S) :
    symplecticGroup ι ℝ :=
  ⟨fromBlocks 1 S 0 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [hS]⟩

private def symplecticLower (S : Matrix ι ι ℝ) (hS : Sᵀ = S) :
    symplecticGroup ι ℝ :=
  ⟨fromBlocks 1 0 S 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [hS]⟩

/-- The center of a real symplectic group of positive rank consists
of the identity and its negative.

Blueprint: unitary_shimura.symplectic_center
-/
theorem mem_center_realSymplecticGroup_iff (i₀ : ι) (g : symplecticGroup ι ℝ) :
    g ∈ Subgroup.center (symplecticGroup ι ℝ) ↔
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 ∨
        (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = -1 := by
  constructor
  · intro hg
    let X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := g
    let A := X.toBlocks₁₁
    let B := X.toBlocks₁₂
    let C := X.toBlocks₂₁
    let D := X.toBlocks₂₂
    have hX : X = fromBlocks A B C D := (fromBlocks_toBlocks X).symm
    have hcomm (u : symplecticGroup ι ℝ) : X * u.val = u.val * X :=
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hg u).symm)
    have hu := hcomm (symplecticUpper 1 transpose_one)
    change X * fromBlocks 1 1 0 1 = fromBlocks 1 1 0 1 * X at hu
    rw [hX, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hu
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add] at hu
    have hC : C = 0 := add_left_cancel (hu.1.symm.trans (add_zero A).symm)
    have hD : D = A := by
      apply add_right_cancel (b := B)
      exact (add_comm D B).trans hu.2.1.symm
    have hl := hcomm (symplecticLower 1 transpose_one)
    change X * fromBlocks 1 0 1 1 = fromBlocks 1 0 1 1 * X at hl
    rw [hX, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hl
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add] at hl
    have hB : B = 0 := add_left_cancel (hl.1.trans (add_zero A).symm)
    have hblocks : X = fromBlocks A 0 0 A := by rw [hX, hB, hC, hD]
    have hA (S : Matrix ι ι ℝ) (hS : Sᵀ = S) : A * S = S * A := by
      have h := hcomm (symplecticUpper S hS)
      change X * fromBlocks 1 S 0 1 = fromBlocks 1 S 0 1 * X at h
      rw [hblocks, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
      simpa only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using h.2.1
    have hoff (i j : ι) (hij : i ≠ j) : A i j = 0 := by
      have h := hA (Matrix.single j j 1) (by simp)
      have h' := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) h
      simpa [hij] using h'
    have hdiag (i j : ι) : A i i = A j j := by
      by_cases hij : i = j
      · subst j
        rfl
      · have h := hA (Matrix.single i j 1 + Matrix.single j i 1) (by
          simp [add_comm])
        have h' := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) h
        simpa [Matrix.mul_add, Matrix.add_mul, hij, Ne.symm hij] using h'
    let c := A i₀ i₀
    have hs : A = c • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases h : i = j
      · subst j
        simpa [c] using hdiag i i₀
      · simp [h, hoff i j h]
    have hsX : X = c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      rw [hblocks, hs]
      calc
        _ = c • fromBlocks (1 : Matrix ι ι ℝ) 0 0 1 := by rw [fromBlocks_smul, smul_zero]
        _ = c • 1 := by rw [fromBlocks_one]
    have hj : X * Matrix.J ι ℝ * Xᵀ = Matrix.J ι ℝ := SymplecticGroup.mem_iff.mp g.property
    rw [hsX, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, mul_one, smul_smul] at hj
    have he := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i₀) (Sum.inl i₀)) hj
    have hc : c ^ 2 = 1 := by
      simpa [Matrix.J, Matrix.fromBlocks, smul_eq_mul, pow_two] using he
    change X = 1 ∨ X = -1
    rcases sq_eq_one_iff.mp hc with hc | hc
    · exact Or.inl (hsX.trans (by rw [hc, one_smul]))
    · exact Or.inr (hsX.trans (by rw [hc, neg_one_smul]))
  · intro hg
    apply Subgroup.mem_center_iff.mpr
    intro u
    apply Subtype.ext
    change u.val * g.val = g.val * u.val
    rcases hg with h | h <;> simp [h]

end Langlands.RealCoveringGroups
