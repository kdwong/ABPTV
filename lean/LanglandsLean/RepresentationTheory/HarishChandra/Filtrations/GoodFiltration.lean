import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneStabilization

/-! # A good filtration for a Lie subalgebra -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]

/-- Some finite generating space gives a filtration whose associated
graded is finitely generated over the smaller graded algebra.

Blueprint: harish_chandra.good_filtration
-/
def HasGoodFiltration (σ : g →ₗ⁅ℂ⁆ End ℂ V) (i : u →ₗ⁅ℂ⁆ g) : Prop :=
  ∃ W : Submodule ℂ V, Module.Finite ℂ W ∧
    (∀ L : Submodule ℂ V, W ≤ L → (∀ X, L ≤ L.comap (σ X)) → L = ⊤) ∧
    ∃ N, filtration σ W N ≤ lower σ W i N

/-- The associated graded condition implies finite generation over
the smaller enveloping algebra.

Blueprint: harish_chandra.good_filtration
-/
theorem HasGoodFiltration.finite [Module.Finite ℂ g]
    {σ : g →ₗ⁅ℂ⁆ End ℂ V} {i : u →ₗ⁅ℂ⁆ g}
    (h : HasGoodFiltration σ i) : IsFinitelyGeneratedLieAction (σ.comp i) := by
  obtain ⟨W,hw,hg,N,hN⟩ := h
  exact finite_of_degree σ W i hg hN

end Langlands.HarishChandra.Osborne
