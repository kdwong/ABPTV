import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic

/-! # Orthogonality from the adjoint action of a special linear matrix -/

open Matrix LieAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix J J ℝ
local notation "𝔰𝔩" => SpecialLinear.sl J ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A determinant-one matrix whose conjugation commutes with transpose
on the trace-zero Lie algebra is orthogonal.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem specialLinearMatrix_transpose_mul_eq_one_of_conjugation_transpose
    (j : J) (U : Matˣ) (hU : (U : Mat).det = 1)
    (h : ∀ X : Mat, X ∈ 𝔰𝔩 →
      ((U : Mat) * X * (↑(U⁻¹) : Mat))ᵀ = (U : Mat) * Xᵀ * (↑(U⁻¹) : Mat)) :
    (U : Mat)ᵀ * (U : Mat) = 1 := by
  let T : Mat := (U : Mat)ᵀ * (U : Mat)
  have hts : Tᵀ = T := by simp [T, transpose_mul]
  have hcomm (X : Mat) (hX : X ∈ 𝔰𝔩) : Commute T X := by
    have hx := h X hX
    rw [transpose_mul, transpose_mul] at hx
    have hc : T * Xᵀ = Xᵀ * T := by
      calc
        T * Xᵀ = (U : Mat)ᵀ * ((U : Mat) * Xᵀ * (↑(U⁻¹) : Mat)) * (U : Mat) := by
          simp only [T, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = (U : Mat)ᵀ * ((↑(U⁻¹) : Mat)ᵀ * (Xᵀ * (U : Mat)ᵀ)) * (U : Mat) := by rw [← hx]
        _ = Xᵀ * T := by
          rw [← Matrix.mul_assoc (U : Mat)ᵀ (↑(U⁻¹) : Mat)ᵀ, ← Matrix.transpose_mul,
            Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_assoc]
    have hc' := congrArg Matrix.transpose hc
    change T * X = X * T
    simpa only [transpose_mul, transpose_transpose, hts] using hc'.symm
  obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single (M := T) (by
    intro p q hpq
    exact (hcomm (Matrix.single p q 1) (Matrix.trace_single_eq_of_ne p q 1 hpq)).symm)
  have hpos : 0 ≤ T j j := by
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((U : Mat) i j)
  have hr₀ : 0 ≤ r := by
    rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hpos
    exact hpos
  have hdet : T.det = 1 := by
    rw [show T = (U : Mat)ᵀ * (U : Mat) from rfl, Matrix.det_mul, Matrix.det_transpose, hU, mul_one]
  have hpow : r ^ Fintype.card J = 1 := by
    rw [← hr, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hdet
    exact hdet
  let : Nonempty J := ⟨j⟩
  have hr₁ : r = 1 :=
    (pow_left_inj₀ hr₀ zero_le_one Fintype.card_ne_zero).mp (hpow.trans (one_pow _).symm)
  change T = 1
  rw [← hr, hr₁, map_one]

end Langlands.RealCoveringGroups
