import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # A generating set for a restricted action -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Enlargement of the acting Lie algebra preserves finite generation.

Blueprint: harish_chandra.generation_restriction
-/
theorem finite_generation_of_restriction {u g V : Type*}
    [LieRing u] [LieAlgebra ℂ u] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    (i : u →ₗ⁅ℂ⁆ g) (h : IsFinitelyGeneratedLieAction (σ.comp i)) :
    IsFinitelyGeneratedLieAction σ := by
  obtain ⟨S,hs,hg⟩ := (lie_generation_iff _).mp h
  exact (lie_generation_iff _).mpr ⟨S,hs,fun U hu hc ↦ hg U hu (fun X ↦ hc (i X))⟩

end Langlands.HarishChandra
