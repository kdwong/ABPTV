import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Complexification of a real skew-Hermitian matrix Lie algebra -/

noncomputable section

open Matrix
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [LieRing U] [LieAlgebra ℝ U]

local notation "L" => Matrix ι ι ℂ

private def extendCompactMatrixLieHom (D : U →ₗ⁅ℝ⁆ L) : (ℂ ⊗[ℝ] U) →ₗ⁅ℂ⁆ L where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (U →ₗ[ℝ] L)).flip D.toLinearMap)
  map_lie' {x y} := by
    let f : (ℂ ⊗[ℝ] U) →ₗ[ℂ] L := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (U →ₗ[ℝ] L)).flip D.toLinearMap)
    have hf (c : ℂ) (X : U) : f (c ⊗ₜ[ℝ] X) = c • D X := by
      simp [f]
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf, D.map_lie, smul_lie, lie_smul,
          smul_smul, mul_comm]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

private theorem extendCompactMatrixLieHom_tmul (D : U →ₗ⁅ℝ⁆ L) (c : ℂ) (X : U) :
    extendCompactMatrixLieHom D (c ⊗ₜ[ℝ] X) = c • D X := by
  change (TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (U →ₗ[ℝ] L)).flip D.toLinearMap)) (c ⊗ₜ[ℝ] X) = _
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A faithful real skew-Hermitian Lie action whose image contains the
diagonal, skew-symmetric and imaginary symmetric matrix generators
identifies the complexified Lie algebra with the full matrix Lie algebra.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_complexificationEquiv_of_skewHermitian_matrix_generators
    (D : U →ₗ⁅ℝ⁆ L) (hD : Function.Injective D) (hskew : ∀ X, (D X)ᴴ = -D X)
    (Z : ι → U) (hZ : ∀ i, D (Z i) = -Complex.I • Matrix.single i i 1)
    (hskewGen : ∀ i j, i ≠ j → ∃ X : U, D X = Matrix.single i j 1 - Matrix.single j i 1)
    (hsymGen : ∀ i j, i ≠ j → ∃ X : U,
      D X = Complex.I • (Matrix.single i j 1 + Matrix.single j i 1)) :
    ∃ e : (ℂ ⊗[ℝ] U) ≃ₗ⁅ℂ⁆ L, ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1 := by
  let f := extendCompactMatrixLieHom D
  have hf (c : ℂ) (X : U) : f (c ⊗ₜ[ℝ] X) = c • D X :=
    extendCompactMatrixLieHom_tmul D c X
  have hdiag (i : ι) : f (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1 := by
    rw [hf, hZ, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    let X := complexificationPart Complex.reLm x
    let Y := complexificationPart Complex.imLm x
    have he : x = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts x
    rw [he, map_add, hf, hf, one_smul] at hx
    have hconj := congrArg Matrix.conjTranspose hx
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hskew, hskew,
      Matrix.conjTranspose_zero] at hconj
    rw [Complex.star_def, Complex.conj_I] at hconj
    have hdx : D X = 0 := by
      have hh : (2 : ℂ) • D X = 0 := by
        rw [show (2 : ℂ) • D X = (D X + Complex.I • D Y) - (-D X + (-Complex.I) • (-D Y)) by
          simp only [neg_smul, smul_neg, neg_neg]
          module, hx, hconj, sub_zero]
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    have hdy : D Y = 0 := by
      rw [hdx, zero_add] at hx
      exact (smul_eq_zero.mp hx).resolve_left Complex.I_ne_zero
    have hX : X = 0 := hD (hdx.trans (map_zero D).symm)
    have hY : Y = 0 := hD (hdy.trans (map_zero D).symm)
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hsurj : Function.Surjective f := by
    have hunit (i j : ι) : Matrix.single i j (1 : ℂ) ∈ LinearMap.range f.toLinearMap := by
      by_cases h : i = j
      · subst j
        exact ⟨Complex.I ⊗ₜ[ℝ] Z i, hdiag i⟩
      obtain ⟨X, hX⟩ := hskewGen i j h
      obtain ⟨Y, hY⟩ := hsymGen i j h
      refine ⟨((2 : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] X + (-Complex.I) ⊗ₜ[ℝ] Y), ?_⟩
      change f (((2 : ℂ)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] X + (-Complex.I) ⊗ₜ[ℝ] Y)) = _
      rw [map_smul, map_add, hf, hf, one_smul, hX, hY, smul_smul, neg_mul,
        Complex.I_mul_I, neg_neg, one_smul]
      rw [show Matrix.single i j (1 : ℂ) - Matrix.single j i 1 +
        (Matrix.single i j 1 + Matrix.single j i 1) = (2 : ℂ) • Matrix.single i j 1 by module,
        smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    intro A
    change A ∈ LinearMap.range f.toLinearMap
    rw [Matrix.matrix_eq_sum_single A]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    have h := (LinearMap.range f.toLinearMap).smul_mem (A i j) (hunit i j)
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using h
  exact ⟨LieEquiv.ofBijective f ⟨hinj, hsurj⟩, hdiag⟩

end Langlands.RealCoveringGroups
