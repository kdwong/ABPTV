import LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientActions
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds

/-! # Gradings on a spanning family of Lie elements -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}
variable {R : Set u} {S : Finset ℝ}

/-- Images of a spanning set suffice.

Blueprint: harish_chandra.spanning_grading
-/
theorem spanning_operators (δ : u →ₗ⁅ℂ⁆ End ℂ W) (hr : Submodule.span ℂ R = ⊤) :
    Submodule.span ℂ (Set.range δ) = Submodule.span ℂ (δ '' R) := by
  change Submodule.span ℂ (Set.range δ.toLinearMap) = Submodule.span ℂ (δ.toLinearMap '' R)
  rw [← Submodule.map_span,hr,Submodule.map_top]
  exact le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx)
    (fun _ hx ↦ Submodule.subset_span hx)

variable (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ w, B (δ Y w) - δ Y (B w) = (t : ℂ) • δ Y w)

include h

/-- Grading identities on the image of the family.

Blueprint: harish_chandra.spanning_grading
-/
theorem graded_operators :
    ∀ Z ∈ δ '' R, ∃ t ∈ S, ∀ w, B (Z w) - Z (B w) = (t : ℂ) • Z w := by
  rintro _ ⟨Y,hY,rfl⟩
  exact h Y hY

/-- The powers are preserved by the grading operator.

Blueprint: harish_chandra.spanning_grading
-/
theorem stable_spanning (hr : Submodule.span ℂ R = ⊤) (j : ℕ) :
    ∀ w ∈ power (Set.range δ) j, B w ∈ power (Set.range δ) j := by
  rw [power_eq_of_span (spanning_operators δ hr)]
  exact fun _ hw ↦ grading_stable (graded_operators h) j hw

/-- A surjection preserves the weight set.

Blueprint: harish_chandra.spanning_grading
-/
theorem grading_image (q : W →ₗ[ℂ] V) (hq : Function.Surjective q)
    (hσ : ∀ Y w, q (δ Y w) = σ Y (q w)) (hA : ∀ w, q (B w) = A (q w)) :
    ∀ Y ∈ R, ∃ t ∈ S, ∀ v, A (σ Y v) - σ Y (A v) = (t : ℂ) • σ Y v := by
  intro Y hY
  obtain ⟨t,ht,ht'⟩ := h Y hY
  exact ⟨t,ht,graded_image q hq hA (hσ Y) ht'⟩

end Langlands.HarishChandra.Jacquet
