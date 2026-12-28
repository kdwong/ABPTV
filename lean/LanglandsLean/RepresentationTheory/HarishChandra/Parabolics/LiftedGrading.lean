import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.SpanningGrading
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Lifting homogeneous directions through a Lie homomorphism -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V g u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [LieRing g] [LieAlgebra ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {A : g} {B : Set g}

/-- Only a spanning family in the image needs to consist of eigenvectors.

Blueprint: harish_chandra.lifted_grading
-/
theorem lifted_grading [Module.Finite ℂ u] (σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ B)
    {c : ℝ} (h : ∀ Y ∈ B, ∃ t : ℝ, c ≤ t ∧ ⁅A,Y⁆ = (t : ℂ) • Y) :
    ∃ (R : Set u) (S : Finset ℝ), Submodule.span ℂ R = ⊤ ∧ (∀ t ∈ S, c ≤ t) ∧
      ∀ Y ∈ R, ∃ t ∈ S, ∀ z v,
        σ z A (σ z (i Y) v) - σ z (i Y) (σ z A v) = (t : ℂ) • σ z (i Y) v := by
  classical
  let U := {Y : u | ∃ t : ℝ, c ≤ t ∧ ⁅A,i Y⁆ = (t : ℂ) • i Y}
  have hR : Submodule.span ℂ U = ⊤ := by
    have hle : Submodule.span ℂ B ≤ (Submodule.span ℂ U).map i.toLinearMap := by
      refine Submodule.span_le.mpr fun X hX ↦ ?_
      have him : X ∈ LinearMap.range i.toLinearMap :=
        (show Submodule.span ℂ B ≤ LinearMap.range i.toLinearMap by
          rw [← hi]
          exact Submodule.span_le.mpr fun _ hx ↦ hx) (Submodule.subset_span hX)
      obtain ⟨Y,hY⟩ := him
      change i Y = X at hY
      subst X
      exact ⟨Y,Submodule.subset_span (h _ hX),rfl⟩
    apply top_unique
    intro X _
    obtain ⟨Y,hY,hXY⟩ := hle (hi.le (Submodule.subset_span (Set.mem_range_self X)))
    change i Y = i X at hXY
    have h₀ : X - Y ∈ Submodule.span ℂ U :=
      Submodule.subset_span ⟨c,le_rfl,by rw [map_sub,hXY,sub_self,lie_zero,smul_zero]⟩
    exact (sub_add_cancel X Y) ▸ Submodule.add_mem _ h₀ hY
  obtain ⟨R,hr,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ U
  choose t ht ha using fun Y : R ↦ show ∃ s : ℝ, c ≤ s ∧ ⁅A,i Y.val⁆ = (s : ℂ) • i Y.val
    from hr Y.property
  refine ⟨R,Finset.univ.image t,he.trans hR,?_,?_⟩
  · intro x hx
    obtain ⟨Y,_,rfl⟩ := Finset.mem_image.mp hx
    exact ht Y
  intro Y hY
  let y : R := ⟨Y,hY⟩
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ y),fun z v ↦ ?_⟩
  have hh := (σ z).map_lie A (i y.val)
  rw [ha y,map_smul,LieRing.of_associative_ring_bracket] at hh
  exact LinearMap.congr_fun hh.symm v

/-- Positive integral weights give the lower bound one.

Blueprint: harish_chandra.lifted_grading
-/
theorem height_directions {K : Type*} [Group K] {P : HarishChandraPair K g}
    {a : Submodule ℂ g} {T : Finset g} (h : Osborne.IsIwasawa P i a A T) :
    ∀ Y ∈ (T : Set g), ∃ t : ℝ, 1 ≤ t ∧ ⁅A,Y⁆ = (t : ℂ) • Y := by
  intro Y hY
  obtain ⟨_,_,n,hn,_,he,_⟩ := h.pairs Y hY
  refine ⟨n,?_,by rw [Complex.ofReal_natCast,he]⟩
  exact_mod_cast hn

end Langlands.HarishChandra.Jacquet
