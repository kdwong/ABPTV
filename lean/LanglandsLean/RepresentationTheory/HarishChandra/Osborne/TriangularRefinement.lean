import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularDegrees

/-! # A refinement of a minimal grading -/

noncomputable section

namespace Langlands.HarishChandra.Osborne

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n]

/-- A grading refining the split grading. The conditions allow positive
root directions inside the centralizer of the split grading element.

Blueprint: harish_chandra.triangular_refinement
-/
structure IsRefinement (i : u →ₗ⁅ℂ⁆ g) (H Δ : g) (S : Set g) (j : n →ₗ⁅ℂ⁆ g) : Prop where
  commute : ⁅Δ,H⁆ = 0
  normalize : ∀ Y, ∃ Z, ⁅Δ,i Y⁆ = i Z
  stable : ∀ X ∈ S, ∀ Y, ∃ Z, ⁅X,i Y⁆ = i Z
  split : ∀ X ∈ S, ∃ Z, ⁅H,X⁆ = i Z
  positive : ∀ X ∈ S, ∃ c : ℂ, 0 < c.re ∧ ⁅Δ,X⁆ = c • X
  negative : ∀ Y, j Y ∈ Submodule.span ℂ {X | ∃ c : ℂ, c.re < 0 ∧ ⁅Δ,X⁆ = c • X}

end Langlands.HarishChandra.Osborne
