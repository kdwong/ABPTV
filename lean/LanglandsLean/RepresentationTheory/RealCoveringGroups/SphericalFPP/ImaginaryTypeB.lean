import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic

/-! # The zero-imaginary type-B root factor

The centralizer roots on a zero imaginary block form a complete type-B
factor. Every remaining centralizer root is supported on its complementary
coordinate block. This is an equality of the original coordinate root sets,
not an assumption about unitarity. This belongs to task 12.
-/

noncomputable section

open Module Langlands.RootData
open scoped Classical

namespace Langlands.RealCoveringGroups

/-- The roots annihilating the imaginary parameter split as the union of
the full B-root set on the real block and centralizer roots on the
nonreal block. No root joins these two coordinate spaces.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem typeB_imaginary_centralizer_root_decomposition
    {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (e : Basis I ℝ X) (f : Basis J ℝ Y)
    (ζ : Y →ₗ[ℝ] ℝ) (hζ : ∀ j, ζ (f j) ≠ 0) :
    {v : X × Y | v ∈ rootSetB (e.prod f) ∧ ζ v.2 = 0} =
      (LinearMap.inl ℝ X Y) '' rootSetB e ∪
      (LinearMap.inr ℝ X Y) '' {y : Y | y ∈ rootSetB f ∧ ζ y = 0} := by
  classical
  ext v
  constructor
  · rintro ⟨hv, hz⟩
    rcases hv with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
    · cases i with
      | inl i =>
        exact Or.inl ⟨ε • e i, Or.inl ⟨i, ε, hε, rfl⟩, by simp [Basis.prod_apply]⟩
      | inr j =>
        refine Or.inr ⟨ε • f j, ⟨Or.inl ⟨j, ε, hε, rfl⟩, ?_⟩, ?_⟩
        · simpa [Basis.prod_apply] using hz
        · simp [Basis.prod_apply]
    · cases i with
      | inl i =>
        cases j with
        | inl j =>
          refine Or.inl ⟨ε • e i + η • e j,
            Or.inr ⟨i, j, fun heq ↦ hij (congrArg Sum.inl heq), ε, η, hε, hη, rfl⟩, ?_⟩
          simp [Basis.prod_apply]
        | inr j =>
          rcases hη with rfl | rfl <;> simp_all [Basis.prod_apply]
      | inr i =>
        cases j with
        | inl j =>
          rcases hε with rfl | rfl <;> simp_all [Basis.prod_apply]
        | inr j =>
          refine Or.inr ⟨ε • f i + η • f j,
            ⟨Or.inr ⟨i, j, fun heq ↦ hij (congrArg Sum.inr heq), ε, η, hε, hη, rfl⟩, ?_⟩, ?_⟩
          · simpa [Basis.prod_apply] using hz
          · simp [Basis.prod_apply]
  · rintro (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hz⟩, rfl⟩)
    · refine ⟨?_, by simp⟩
      rcases hx with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
      · exact Or.inl ⟨Sum.inl i, ε, hε, by simp [Basis.prod_apply]⟩
      · refine Or.inr ⟨Sum.inl i, Sum.inl j, fun heq ↦ hij (Sum.inl.inj heq),
          ε, η, hε, hη, ?_⟩
        simp [Basis.prod_apply]
    · refine ⟨?_, hz⟩
      rcases hy with ⟨j, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
      · exact Or.inl ⟨Sum.inr j, ε, hε, by simp [Basis.prod_apply]⟩
      · refine Or.inr ⟨Sum.inr i, Sum.inr j, fun heq ↦ hij (Sum.inr.inj heq),
          ε, η, hε, hη, ?_⟩
        simp [Basis.prod_apply]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.typeB_imaginary_centralizer_root_decomposition
