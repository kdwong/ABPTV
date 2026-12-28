import Mathlib.Algebra.Lie.Killing
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Cartan involutions of real semisimple Lie algebras

For a Lie algebra automorphism the Cartan condition is involutivity
and positivity of the negative of the twisted Killing form.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The Killing form with a Lie automorphism in the second argument, multiplied
by minus one.

Blueprint: unitary_shimura.cartan_involutions
-/
def cartanForm (ϑ : L ≃ₗ⁅ℝ⁆ L) : LinearMap.BilinForm ℝ L :=
  -(killingForm ℝ L).compl₂ ϑ.toLinearMap

/-- A Cartan involution of a finite-dimensional real semisimple Lie algebra is
an involutive Lie automorphism with positive definite twisted Killing form.

Blueprint: unitary_shimura.cartan_involutions
-/
def IsCartanInvolution [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) : Prop :=
  Function.Involutive ϑ ∧ (cartanForm ϑ).toQuadraticMap.PosDef

/-- Involutivity and invariance of the Killing form imply symmetry of the
twisted Killing form.

Blueprint: unitary_shimura.cartan_involutions
-/
theorem cartanForm_isSymm (ϑ : L ≃ₗ⁅ℝ⁆ L) (hϑ : Function.Involutive ϑ) :
    (cartanForm ϑ).IsSymm := by
  constructor
  intro x y
  change -killingForm ℝ L x (ϑ y) = -killingForm ℝ L y (ϑ x)
  congr 1
  have h := LieAlgebra.killingForm_of_equiv_apply ϑ y (ϑ x)
  rw [hϑ x] at h
  exact (LieModule.traceForm_comm ℝ L L x (ϑ y)).trans h

end Langlands.RealCoveringGroups
