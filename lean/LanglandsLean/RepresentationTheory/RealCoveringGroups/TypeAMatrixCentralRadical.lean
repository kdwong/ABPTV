import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity

/-! # The central solvable radical of the full real matrix Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

/-- Negative transpose is a Lie automorphism of the full matrix algebra.

Blueprint: unitary_shimura.type_a_matrix_cartan_involution
-/
def typeAMatrixNegativeTranspose (J : Type*) [Fintype J] [DecidableEq J] :
    Matrix J J ℝ ≃ₗ⁅ℝ⁆ Matrix J J ℝ where
  toFun X := -Xᵀ
  invFun X := -Xᵀ
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' X Y := by simp only [Matrix.transpose_add, neg_add]
  map_smul' c X := by simp only [Matrix.transpose_smul, smul_neg, RingHom.id_apply]
  map_lie' {X Y} := by
    change -(X * Y - Y * X)ᵀ = (-Xᵀ) * (-Yᵀ) - (-Yᵀ) * (-Xᵀ)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub, neg_mul_neg]

variable {J V : Type*} [Fintype J] [DecidableEq J] [LieRing V] [LieAlgebra ℝ V]

local notation "M" => Matrix J J ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A real Lie algebra isomorphic to the full matrix Lie algebra has
central solvable radical.

Blueprint: unitary_shimura.type_a_matrix_central_radical
-/
theorem typeAMatrix_hasCentralRadical_of_lieEquiv [FiniteDimensional ℝ V]
    (D : V ≃ₗ⁅ℝ⁆ M) : HasCentralRadical ℝ V := by
  let θ := (D.trans (typeAMatrixNegativeTranspose J)).trans D.symm
  exact hasCentralRadical_of_posDef_derived_cartanForm θ
    (posDef_derived_cartanForm_of_faithful_matrix θ D.toLieHom D.injective
      (fun X ↦ D.apply_symm_apply _))

/-- The trace-zero real matrix Lie algebra has nondegenerate Killing form.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem isKilling_typeASpecialLinear [Nonempty J] : IsKilling ℝ (SpecialLinear.sl J ℝ) := by
  letI : HasCentralRadical ℝ M :=
    typeAMatrix_hasCentralRadical_of_lieEquiv (LieEquiv.refl : M ≃ₗ⁅ℝ⁆ M)
  let D : LieSubalgebra ℝ M := derivedSeries ℝ M 1
  have hD : D = (SpecialLinear.sl J ℝ) := TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl ℝ J
  exact hD ▸ (isKilling_derivedSeries : IsKilling ℝ D)


end Langlands.RealCoveringGroups
