import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import Mathlib.Algebra.Lie.CartanCriterion

/-! # The central solvable radical of the full real matrix Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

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

/-- The trace-zero real matrix Lie algebra has nondegenerate Killing form. -/
theorem isKilling_typeASpecialLinear [Nonempty J] : IsKilling ℝ (SpecialLinear.sl J ℝ) := by
  letI : HasCentralRadical ℝ M :=
    typeAMatrix_hasCentralRadical_of_lieEquiv (LieEquiv.refl : M ≃ₗ⁅ℝ⁆ M)
  let D : LieSubalgebra ℝ M := derivedSeries ℝ M 1
  have hD : D = (SpecialLinear.sl J ℝ) := TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl ℝ J
  exact hD ▸ (isKilling_derivedSeries : IsKilling ℝ D)


end Langlands.RealCoveringGroups
