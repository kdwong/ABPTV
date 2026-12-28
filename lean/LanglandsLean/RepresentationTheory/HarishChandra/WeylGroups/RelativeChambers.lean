import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks

/-! # The sign chambers of a finite arrangement -/

noncomputable section

open Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {H L : Type*} [Fintype H] [AddCommGroup L] [Module ℝ L]

/-- A chamber is specified by the walls negative at a regular point.

Blueprint: unitary_shimura.relative_chambers
-/
abbrev SignChamber (γ : H → Dual ℝ L) :=
  {S : Finset H // ∃ y, (∀ t, γ t y ≠ 0) ∧ (∀ t, t ∈ S ↔ γ t y < 0)}

namespace SignChamber

variable {γ : H → Dual ℝ L}

omit [Fintype H] in
/-- Every chamber contains a regular point.

Blueprint: unitary_shimura.relative_chambers
-/
theorem exists_point (i : SignChamber γ) :
    ∃ y, (∀ t, γ t y ≠ 0) ∧ (∀ t, t ∈ i.val ↔ γ t y < 0) :=
  i.property

/-- Realize the signs of an arbitrary regular point.

Blueprint: unitary_shimura.relative_chambers
-/
theorem of_regular (y : L) (hy : ∀ t, γ t y ≠ 0) :
    ∃ i : SignChamber γ, ∀ t, t ∈ i.val ↔ γ t y < 0 := by
  classical
  let S := Finset.univ.filter fun t ↦ γ t y < 0
  have he (t) : t ∈ S ↔ γ t y < 0 := by simp [S]
  exact ⟨⟨S,y,hy,he⟩,he⟩

/-- The common positive and negative points give opposite chambers.

Blueprint: unitary_shimura.relative_chambers
-/
theorem ends (p : L) (hp : ∀ t, γ t p = 1) :
    ∃ s t : SignChamber γ, s.val = ∅ ∧ t.val = Finset.univ := by
  refine ⟨⟨∅,p,?_,?_⟩,⟨Finset.univ,-p,?_,?_⟩,rfl,rfl⟩
  · simp [hp]
  · simp [hp]
  · simp [hp]
  · simp [hp]

end SignChamber

end Langlands.RealCoveringGroups.StandardIntegral
