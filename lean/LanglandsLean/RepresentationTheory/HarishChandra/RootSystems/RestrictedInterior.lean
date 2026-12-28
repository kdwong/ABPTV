import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter

/-! # The point with value one on the simple restricted roots -/

noncomputable section

open RootPairing Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι U W : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} [R.IsRootSystem]

/-- The simple roots are a basis, also in rank zero.

Blueprint: unitary_shimura.restricted_interior
-/
theorem restricted_interior (Δ : R.Base) :
    ∃ y : Dual ℝ U, ∀ j ∈ Δ.support, 0 < y (R.root j) := by
  let y := Δ.toWeightBasis.constr ℝ (fun _ ↦ (1 : ℝ))
  refine ⟨y,fun j hj ↦ ?_⟩
  have he : y (Δ.toWeightBasis ⟨j,hj⟩) = 1 := Basis.constr_basis _ _ _ _
  rw [Δ.toWeightBasis_apply] at he
  exact lt_of_lt_of_eq zero_lt_one he.symm

end Langlands.RealCoveringGroups.StandardIntegral
