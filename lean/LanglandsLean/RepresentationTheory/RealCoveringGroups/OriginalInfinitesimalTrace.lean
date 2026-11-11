import Mathlib.Algebra.Lie.Solvable
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Traces on the original derived ideal

The original trace of the original infinitesimal action annihilates
the real span of the original Lie brackets, hence the actual derived
ideal. Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace of the actual real infinitesimal representation vanishes
on the original first derived ideal.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem trace_eq_zero_of_mem_derivedSeries_one
    {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (X : L)
    (hX : X ∈ LieAlgebra.derivedSeries ℝ L 1) :
    LinearMap.trace ℂ V (σ X) = 0 := by
  let t : L →ₗ[ℝ] ℂ :=
    ((LinearMap.trace ℂ V).restrictScalars ℝ).comp σ.toLinearMap
  have hker : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ t.ker := by
    change ((LieAlgebra.derivedSeries ℝ L 1 : LieSubalgebra ℝ L) : Submodule ℝ L) ≤ t.ker
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨Y, Z, rfl⟩
    change LinearMap.trace ℂ V (σ ⁅Y, Z⁆) = 0
    rw [σ.map_lie, LinearMap.trace_lie]
  exact hker hX

end Langlands.RealCoveringGroups
