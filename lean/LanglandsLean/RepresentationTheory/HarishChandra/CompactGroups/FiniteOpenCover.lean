import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitalDifferential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite translates covering the compact group -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

/-- Local finiteness of the regular action gives the finite covering.

Blueprint: harish_chandra.finite_open_cover
-/
theorem principal_cover {K : Type*} [Group K] (G : ComplexAffineGroup K)
    (t : G.Coord) (ht : G.point 1 t = 1) :
    ∃ F : Finset K, ∀ k, ∃ g ∈ F, G.point (g⁻¹*k) t ≠ 0 := by
  classical
  let f := fun x ↦ G.point x t
  have hf : G.Regular f := ⟨t,fun _ ↦ rfl⟩
  obtain ⟨W,hW,hw⟩ := (regularFunctions.translate (scalar_regular hf)).1
  let l (g : K) : Dual ℂ W := (LinearMap.proj g⁻¹).comp W.subtype
  obtain ⟨S,hS,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ)
    (Set.range l)).mp (IsNoetherian.noetherian _)
  choose g hg using fun x : S ↦ hS x.property
  refine ⟨Finset.univ.image g,fun k ↦ ?_⟩
  let w : W := ⟨_,hw k⟩
  by_contra! hn
  have hh : Submodule.span ℂ (Set.range l) ≤ LinearMap.ker (Module.Dual.eval ℂ W w) := by
    rw [he]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have h : l (g ⟨x,hx⟩) = x := hg ⟨x,hx⟩
    rw [← h]
    exact hn _ (Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩)
  have h : G.point (k⁻¹*k) t = 0 := hh (Submodule.subset_span (Set.mem_range_self k))
  rw [inv_mul_cancel,ht] at h
  exact one_ne_zero h

end Langlands.HarishChandra.Orbit
