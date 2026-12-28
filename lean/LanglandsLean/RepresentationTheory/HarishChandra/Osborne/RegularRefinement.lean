import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # The centralizer and root spaces for a regular refinement -/

noncomputable section

open LieAlgebra Module

namespace Langlands.HarishChandra.Osborne

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n]

/-- A refinement by a regular semisimple element, with the two
collections of root directions spanning its adjoint image.

Blueprint: harish_chandra.regular_refinement
-/
structure IsRegularRefinement (i : u →ₗ⁅ℂ⁆ g) (H Δ : g) (S : Set g) (j : n →ₗ⁅ℂ⁆ g)
    : Prop extends IsRefinement i H Δ S j where
  span : ∀ X, ⁅Δ,X⁆ ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S
  abelian : ∀ X : g, ⁅Δ,X⁆ = 0 → ∀ Y : g, ⁅Δ,Y⁆ = 0 → ⁅X,Y⁆ = 0
  semisimple : ∀ X : g, ⁅Δ,X⁆ = 0 → (ad ℂ g X).IsSemisimple

variable {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (h : IsRegularRefinement i H Δ S j)

private theorem bracket_derived (X Y : g) : ⁅X,Y⁆ ∈ derivedSeries ℂ g 1 := by
  rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) (LieSubmodule.mem_top Y)

include h

/-- Each nonzero weight space is contained in the derived ideal.

Blueprint: harish_chandra.regular_refinement
-/
theorem IsRegularRefinement.le_derived :
    LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S ≤
      (derivedSeries ℂ g 1).toSubmodule := by
  have hm (X : g) (c : ℂ) (hc : c ≠ 0) (he : ⁅Δ,X⁆ = c • X) :
      X ∈ (derivedSeries ℂ g 1).toSubmodule := by
    have hx := (derivedSeries ℂ g 1).toSubmodule.smul_mem c⁻¹
      (show ⁅Δ,X⁆ ∈ (derivedSeries ℂ g 1).toSubmodule from bracket_derived Δ X)
    rwa [he,inv_smul_smul₀ hc] at hx
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨Y,rfl⟩
    have hh : Submodule.span ℂ {X | ∃ c : ℂ, c.re < 0 ∧ ⁅Δ,X⁆ = c • X} ≤
        (derivedSeries ℂ g 1).toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro X ⟨c,hc,he⟩
      exact hm X c (fun e ↦ hc.ne (congrArg Complex.re e)) he
    exact hh (h.negative Y)
  intro X hX
  obtain ⟨c,hc,he⟩ := h.positive X hX
  exact hm X c (fun e ↦ hc.ne' (congrArg Complex.re e)) he

/-- The Killing orthogonal lies in the abelian semisimple centralizer.

Blueprint: harish_chandra.regular_refinement
-/
theorem IsRegularRefinement.orthogonal [Module.Finite ℂ g] [HasCentralRadical ℂ g]
    (X : g) (hx : ∀ Y ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S,
      killingForm ℂ g X Y = 0) : ⁅Δ,X⁆ = 0 := by
  refine derived_separation _ (bracket_derived Δ X) fun Y ↦ ?_
  rw [← LieModule.traceForm_apply_lie_apply ℂ g g Y Δ X,
    LieModule.traceForm_comm ℂ g g ⁅Y,Δ⁆ X,← lie_skew,map_neg,neg_eq_zero]
  exact hx _ (h.span Y)

end Langlands.HarishChandra.Osborne
