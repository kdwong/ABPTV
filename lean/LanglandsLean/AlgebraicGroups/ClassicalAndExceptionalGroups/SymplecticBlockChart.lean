import Mathlib.LinearAlgebra.SymplecticGroup

/-! # The symplectic block factorization at the identity -/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {R l : Type*} [CommRing R] [Fintype l] [DecidableEq l]

local notation "Mat" => Matrix l l R

/-- The product of a lower symmetric shear, a block diagonal isometry,
and an upper symmetric shear. -/
def symplecticBlockChartMatrix (a : Matˣ) (p q : Mat) :
    Matrix (l ⊕ l) (l ⊕ l) R :=
  fromBlocks (a : Mat) ((a : Mat) * q) (p * (a : Mat))
    (((a⁻¹ : Matˣ) : Mat)ᵀ + p * ((a : Mat) * q))

/-- The three factors of the block chart preserve the standard symplectic form.

Blueprint: classical_and_exceptional_groups.symplectic_block_chart
-/
theorem symplecticBlockChartMatrix_mem (a : Matˣ) (p q : Mat)
    (hp : pᵀ = p) (hq : qᵀ = q) :
    symplecticBlockChartMatrix a p q ∈ Matrix.symplecticGroup l R := by
  let A : Mat := a
  let U : Mat := (a⁻¹ : Matˣ)
  have hUA : U * A = 1 := a.inv_mul
  have hdiag : fromBlocks A 0 0 Uᵀ ∈ Matrix.symplecticGroup l R := by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    have h := congrArg Matrix.transpose hUA
    simp only [transpose_mul, transpose_one] at h
    simp [h]
  have hlower : fromBlocks 1 0 p 1 ∈ Matrix.symplecticGroup l R := by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp [hp]
  have hupper : fromBlocks 1 q 0 1 ∈ Matrix.symplecticGroup l R := by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp [hq]
  have h := mul_mem (mul_mem hlower hdiag) hupper
  simpa [symplecticBlockChartMatrix, A, U, fromBlocks_multiply, mul_assoc, add_comm] using h

/-- The shear matrices of a symplectic block matrix with invertible
upper-left block are symmetric and recover all its entries.

Blueprint: classical_and_exceptional_groups.symplectic_block_chart
-/
theorem symplecticBlockChart_recover (a : Matˣ) (b c d : Mat)
    (h : fromBlocks (a : Mat) b c d ∈ Matrix.symplecticGroup l R) :
    let p := c * ((a⁻¹ : Matˣ) : Mat)
    let q := ((a⁻¹ : Matˣ) : Mat) * b
    pᵀ = p ∧ qᵀ = q ∧ symplecticBlockChartMatrix a p q = fromBlocks (a : Mat) b c d := by
  dsimp only
  let A : Mat := a
  let U : Mat := (a⁻¹ : Matˣ)
  let p := c * U
  let q := U * b
  have hAU : A * U = 1 := a.mul_inv
  have hUA : U * A = 1 := a.inv_mul
  have hUAT : Uᵀ * Aᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hAU
  have hAq : A * q = b := by rw [show q = U * b from rfl, ← mul_assoc, hAU, one_mul]
  have hpA : p * A = c := by rw [show p = c * U from rfl, mul_assoc, hUA, mul_one]
  obtain ⟨hc, hb, hd⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  change Aᵀ * c = cᵀ * A at hc
  change Aᵀ * d - cᵀ * b = 1 at hd
  have hp : pᵀ = p := by
    change (c * U)ᵀ = c * U
    rw [transpose_mul]
    calc
      Uᵀ * cᵀ = Uᵀ * (cᵀ * A) * U := by rw [mul_assoc, mul_assoc, hAU, mul_one]
      _ = c * U := by rw [← hc, ← mul_assoc, hUAT, one_mul]
  have hd' : d = Uᵀ + p * b := by
    have he : Aᵀ * d = 1 + cᵀ * b := sub_eq_iff_eq_add.mp hd
    calc
      d = Uᵀ * (Aᵀ * d) := by rw [← mul_assoc, hUAT, one_mul]
      _ = Uᵀ + p * b := by
        rw [he, mul_add, mul_one, ← mul_assoc, ← transpose_mul]
        exact congrArg (fun m : Mat ↦ Uᵀ + m * b) hp
  have hq : qᵀ = q := by
    change (U * b)ᵀ = U * b
    rw [transpose_mul]
    have hb' : bᵀ * Uᵀ + bᵀ * p * b = U * b + bᵀ * p * b := by
      simpa only [hd', transpose_add, transpose_transpose, transpose_mul, hp, mul_add, add_mul,
        mul_assoc] using hb
    exact add_right_cancel hb'
  refine ⟨hp, hq, ?_⟩
  change fromBlocks A (A * q) (p * A) (Uᵀ + p * (A * q)) = fromBlocks A b c d
  rw [hAq, hpA, ← hd']

end Langlands.ClassicalAndExceptionalGroups
