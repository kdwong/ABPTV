import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SolvableTrace
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # Reductivity from the ambient Killing form -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra

variable {l g : Type*} [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [Module.Finite ℂ g] [HasCentralRadical ℂ g]

/-- Orthogonality to the image already gives orthogonality to the ambient algebra.

Blueprint: harish_chandra.reductive_embedding
-/
theorem reductive_embedding (j : l →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (h : ∀ Z, (∀ Y, killingForm ℂ g (j Z) (j Y) = 0) →
      ∀ X, killingForm ℂ g (j Z) X = 0) : HasCentralRadical ℂ l := by
  refine ⟨le_antisymm ?_ (center_le_radical ℂ l)⟩
  intro Z hZ X
  apply hj
  rw [map_zero]
  have hx : j ⁅X,Z⁆ ∈ derivedSeries ℂ g 1 := by
    rw [j.map_lie,derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have ht (Y) : killingForm ℂ g (j ⁅X,Z⁆) (j Y) = 0 := by
    have : Module.Finite ℂ l := Module.Finite.of_injective j.toLinearMap hj
    let := LieRingModule.compLieHom g j
    have := LieModule.compLieHom g j
    exact solvable_trace (radical ℂ l) X Y ⟨Z,hZ⟩ g
  apply Osborne.derived_separation _ hx
  intro Y
  rw [killingForm,LieModule.traceForm_comm]
  exact h _ ht Y

end Langlands.HarishChandra
