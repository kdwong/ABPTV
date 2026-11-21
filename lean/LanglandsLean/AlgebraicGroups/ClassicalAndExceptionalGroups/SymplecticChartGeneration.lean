import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockChart
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.NoncommRing

/-! # Reaching the symplectic block chart by a lower shear -/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.ClassicalAndExceptionalGroups

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι K

private theorem exists_symmetric_shear_of_diagonal (A Y Z : Mat) (d : ι → K)
    (hSym : A * diagonal d = diagonal d * Aᵀ)
    (hRight : A * Y + diagonal d * Z = 1) :
    ∃ Q : Mat, Qᵀ = Q ∧ IsUnit (A + diagonal d * Q) := by
  classical
  let D : Mat := diagonal d
  let E : Mat := diagonal fun i ↦ (d i)⁻¹
  let P : Mat := diagonal fun i ↦ if d i = 0 then 0 else 1
  have hDE : D * E = P := by
    dsimp only [D, E, P]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [h]
  have hED : E * D = P := by
    simpa only [transpose_mul, D, E, P, diagonal_transpose] using congrArg transpose hDE
  have hPD : P * D = D := by
    dsimp only [P, D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [h]
  have hPP : P * P = P := by
    dsimp only [P]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [h]
  have hAP : P * (A * P) = A * P := by
    calc
      P * (A * P) = (P * D) * (Aᵀ * E) := by
        rw [← hDE, ← mul_assoc A D E, hSym]
        noncomm_ring
      _ = A * P := by rw [hPD, ← mul_assoc, ← hSym, mul_assoc, hDE]
  have hEAP : E * A * P = P * Aᵀ * E := by
    calc
      E * A * P = E * (A * D) * E := by rw [← hDE]; noncomm_ring
      _ = P * Aᵀ * E := by rw [hSym, ← mul_assoc E D Aᵀ, hED]
  let Q := E - E * A * P
  have hQ : Qᵀ = Q := by
    dsimp only [Q]
    rw [transpose_sub, transpose_mul, transpose_mul,
      show Eᵀ = E from diagonal_transpose _, show Pᵀ = P from diagonal_transpose _,
      ← mul_assoc P Aᵀ E, ← hEAP]
  refine ⟨Q, hQ, ?_⟩
  let N : Mat := 1 - P
  let F : Mat := A * N + P
  have hF : A + D * Q = F := by
    calc
      A + D * Q = A + (D * E) - (D * E) * (A * P) := by dsimp only [Q]; noncomm_ring
      _ = F := by rw [hDE, hAP]; dsimp only [F, N]; noncomm_ring
  have hNP : N * P = 0 := by rw [show N = 1 - P from rfl, sub_mul, one_mul, hPP, sub_self]
  have hFP : F * P = P := by
    rw [show F = A * N + P from rfl, add_mul, mul_assoc, hNP, mul_zero, zero_add, hPP]
  have hFN : F * N = A * N := by
    calc
      F * N = F - F * P := by dsimp only [N]; rw [mul_sub, mul_one]
      _ = A * N := by rw [hFP]; exact add_sub_cancel_right _ _
  have hND : N * D = 0 := by rw [show N = 1 - P from rfl, sub_mul, one_mul, hPD, sub_self]
  have hNAP : N * (A * P) = 0 := by
    rw [show N = 1 - P from rfl, sub_mul, one_mul, hAP, sub_self]
  have hNANY : N * (A * N) * Y = N := by
    have hNY := congrArg (fun m : Mat ↦ N * m) hRight
    change N * (A * Y + D * Z) = N * 1 at hNY
    rw [mul_add, ← mul_assoc N D Z, hND, zero_mul, add_zero, mul_one] at hNY
    rw [show A * N = A - A * P by dsimp only [N]; rw [mul_sub, mul_one],
      mul_sub, hNAP, sub_zero, mul_assoc, hNY]
  change IsUnit (A + D * Q)
  rw [hF]
  apply IsUnit.of_mul_eq_one (N * Y + P - P * (A * N) * Y)
  calc
    _ = (F * N) * Y + F * P - (F * P) * (A * N) * Y := by noncomm_ring
    _ = P + N * (A * N) * Y := by
      rw [hFN, hFP]
      dsimp only [N]
      noncomm_ring
    _ = 1 := by rw [hNANY]; exact add_sub_cancel _ _

private theorem exists_symmetric_shear (A B Y Z : Mat) (hSym : A * Bᵀ = B * Aᵀ)
    (hRight : A * Y + B * Z = 1) : ∃ Q : Mat, Qᵀ = Q ∧ IsUnit (A + B * Q) := by
  obtain ⟨left, right, d, hd⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal B
  let L : Mat := (left.map Matrix.TransvectionStruct.toMatrix).prod
  let V : Mat := (right.map Matrix.TransvectionStruct.toMatrix).prod
  have hL : IsUnit L := IsUnit.of_mul_eq_one _ (Matrix.TransvectionStruct.prod_mul_reverse_inv_prod left)
  have hV : IsUnit V := IsUnit.of_mul_eq_one _ (Matrix.TransvectionStruct.prod_mul_reverse_inv_prod right)
  let U : Mat := ((hL.unit⁻¹ : Matˣ) : Mat)
  let W : Mat := ((hV.unit⁻¹ : Matˣ) : Mat)
  have hLU : L * U = 1 := hL.mul_val_inv
  have hVW : V * W = 1 := hV.mul_val_inv
  have hWV : W * V = 1 := hV.val_inv_mul
  have hWtVt : Wᵀ * Vᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hVW
  have hVtWt : Vᵀ * Wᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hWV
  let A' := L * A * Wᵀ
  let B' := L * B * V
  have hdiag : B' = diagonal d := hd
  have hSym' : A' * (B')ᵀ = B' * (A')ᵀ := by
    calc
      _ = L * A * (Wᵀ * Vᵀ) * Bᵀ * Lᵀ := by
        simp only [A', B', transpose_mul]
        noncomm_ring
      _ = L * B * (V * W) * Aᵀ * Lᵀ := by
        rw [hWtVt, hVW, mul_one, mul_one]
        simpa [mul_assoc] using congrArg (fun m : Mat ↦ L * m * Lᵀ) hSym
      _ = _ := by
        simp only [A', B', transpose_mul, transpose_transpose]
        noncomm_ring
  let Y' := Vᵀ * Y * U
  let Z' := W * Z * U
  have hRight' : A' * Y' + B' * Z' = 1 := by
    calc
      _ = L * A * (Wᵀ * Vᵀ) * Y * U + L * B * (V * W) * Z * U := by
        dsimp only [A', B', Y', Z']
        noncomm_ring
      _ = L * (A * Y + B * Z) * U := by rw [hWtVt, hVW, mul_one, mul_one]; noncomm_ring
      _ = 1 := by rw [hRight, mul_one, hLU]
  rw [hdiag, diagonal_transpose] at hSym'
  rw [hdiag] at hRight'
  obtain ⟨Q', hQ', hF'⟩ := exists_symmetric_shear_of_diagonal A' Y' Z' d hSym' hRight'
  let Q := V * Q' * Vᵀ
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, transpose_mul, transpose_transpose, hQ', mul_assoc]
  have hF : L * (A + B * Q) * Wᵀ = A' + diagonal d * Q' := by
    rw [← hdiag]
    calc
      _ = A' + B' * Q' * (Vᵀ * Wᵀ) := by
        dsimp only [A', B', Q]
        noncomm_ring
      _ = _ := by rw [hVtWt, mul_one]
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp (hF.symm ▸ hF')).1).2

/-- A symplectic matrix over a field can be brought into the block chart
by right multiplication with a lower symmetric shear.

Blueprint: classical_and_exceptional_groups.symplectic_chart_generation
-/
theorem exists_symplectic_lower_shear_to_block_chart
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hg : g ∈ Matrix.symplecticGroup ι K) :
    ∃ Q : Mat, Qᵀ = Q ∧
      IsUnit ((g * fromBlocks 1 0 Q 1).toBlocks₁₁) := by
  rw [← fromBlocks_toBlocks g] at hg ⊢
  have ht := SymplecticGroup.transpose_mem hg
  rw [fromBlocks_transpose] at ht
  obtain ⟨hSym, _, hRight⟩ := SymplecticGroup.fromBlocks_mem_iff.mp ht
  simp only [transpose_transpose] at hSym hRight
  obtain ⟨Q, hQ, hF⟩ := exists_symmetric_shear _ _ _ (-g.toBlocks₂₁ᵀ) hSym
    (by simpa only [mul_neg, ← sub_eq_add_neg] using hRight)
  refine ⟨Q, hQ, ?_⟩
  simpa only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, mul_one] using hF

/-- Every symplectic matrix over a field is a product of two matrices in the block chart.

Blueprint: classical_and_exceptional_groups.symplectic_chart_generation
-/
theorem exists_symplectic_block_chart_mul
    (g : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hg : g ∈ Matrix.symplecticGroup ι K) :
    ∃ x y : Matrix (ι ⊕ ι) (ι ⊕ ι) K,
      x ∈ Matrix.symplecticGroup ι K ∧ y ∈ Matrix.symplecticGroup ι K ∧
      IsUnit x.toBlocks₁₁ ∧ IsUnit y.toBlocks₁₁ ∧ x * y = g := by
  obtain ⟨Q, hQ, hF⟩ := exists_symplectic_lower_shear_to_block_chart g hg
  have hLower (P : Mat) (hP : Pᵀ = P) :
      fromBlocks 1 0 P 1 ∈ Matrix.symplecticGroup ι K := by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp [hP]
  have hNeg : (-Q)ᵀ = -Q := by rw [transpose_neg, hQ]
  refine ⟨g * fromBlocks 1 0 Q 1, fromBlocks 1 0 (-Q) 1, mul_mem hg (hLower Q hQ),
    hLower (-Q) hNeg, hF, isUnit_one, ?_⟩
  rw [mul_assoc]
  have hInv :
      fromBlocks (1 : Mat) 0 Q (1 : Mat) * fromBlocks (1 : Mat) 0 (-Q) (1 : Mat) = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  rw [hInv, mul_one]

end Langlands.ClassicalAndExceptionalGroups
