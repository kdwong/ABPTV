import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ReesOperators
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The Lie algebra of homogeneous operators for a nilpotent action -/

noncomputable section

open Module LieSubalgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The normalizer criterion for containment of a generated Lie algebra.

Blueprint: harish_chandra.rees_nilpotent
-/
theorem lieSpan_le_of_normalizes {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {A : Set L} {W : Submodule ℂ L} (hs : A ⊆ W)
    (h : ∀ X ∈ A, ∀ Y ∈ W, ⁅X,Y⁆ ∈ W) :
    (lieSpan ℂ L A : Submodule ℂ L) ≤ W := by
  have aux (X : L) (hx : X ∈ lieSpan ℂ L A) : X ∈ W ∧ ∀ Y ∈ W, ⁅X,Y⁆ ∈ W := by
    induction hx using lieSpan_induction with
    | mem x hx => exact ⟨hs hx, h x hx⟩
    | zero => exact ⟨W.zero_mem, fun y _ ↦ by rw [zero_lie]; exact W.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨W.add_mem hx.1 hy.1, fun z hz ↦ by
        rw [add_lie]; exact W.add_mem (hx.2 z hz) (hy.2 z hz)⟩
    | smul c x _ hx =>
      exact ⟨W.smul_mem c hx.1, fun z hz ↦ by rw [smul_lie]; exact W.smul_mem c (hx.2 z hz)⟩
    | lie x y _ _ hx hy =>
      exact ⟨hx.2 y hy.1, fun z hz ↦ by
        rw [lie_lie]; exact W.sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))⟩
  exact fun x hx ↦ (aux x hx).1

variable {u V : Type*} [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  (σ : u →ₗ⁅ℂ⁆ End ℂ V)

private theorem rees_bound :
    (lieSpan ℂ _ (reesGenerators σ) : Submodule ℂ _) ≤
      Submodule.span ℂ {T | ∃ j : ℕ, ∃ X ∈ lowerCentralSeries ℂ u u (j-1),
        shift j (σ X) = T} := by
  apply lieSpan_le_of_normalizes
  · rintro _ (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩)
    · exact Submodule.subset_span ⟨0,x,by simp,rfl⟩
    · exact Submodule.subset_span ⟨1,x,by simp,rfl⟩
  intro T hT S hS
  induction hS using Submodule.span_induction with
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
  | mem S hS =>
    obtain ⟨j,X,hX,rfl⟩ := hS
    rcases hT with ⟨_,⟨Y,rfl⟩,rfl⟩|⟨_,⟨Y,rfl⟩,rfl⟩
    · rw [shift_bracket, zero_add, ← σ.map_lie]
      exact Submodule.subset_span ⟨j,_, LieSubmodule.lie_mem _ hX, rfl⟩
    · rw [shift_bracket, ← σ.map_lie]
      refine Submodule.subset_span ⟨1+j, ⁅Y,X⁆, ?_, rfl⟩
      have hh : ⁅Y,X⁆ ∈ lowerCentralSeries ℂ u u (j-1+1) := by
        rw [lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top Y) hX
      exact antitone_lowerCentralSeries ℂ u u (by omega) hh

set_option maxHeartbeats 650000 in
/-- Nilpotence bounds the degree and finite dimensionality bounds
the dimension in each degree.

Blueprint: harish_chandra.rees_nilpotent
-/
theorem finite_rees [Module.Finite ℂ u] [LieModule.IsNilpotent u u] :
    Module.Finite ℂ (lieSpan ℂ _ (reesGenerators σ)) := by
  obtain ⟨d,hd⟩ := LieModule.IsNilpotent.nilpotent ℂ u u
  let R (i : Fin (d+1)) := LinearMap.range ((shift i.val).comp σ.toLinearMap)
  have hR : Module.Finite ℂ (⨆ i, R i : Submodule ℂ (End ℂ (ℕ → V))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_iSup R (fun i ↦ Submodule.FG.of_finite))
  have hs : (lieSpan ℂ _ (reesGenerators σ) : Submodule ℂ _) ≤ ⨆ i, R i := by
    refine (rees_bound σ).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,X,hX,rfl⟩
    by_cases hj : j < d+1
    · exact (le_iSup R ⟨j,hj⟩) (show shift j (σ X) ∈ R ⟨j,hj⟩ from ⟨X,rfl⟩)
    have he := antitone_lowerCentralSeries ℂ u u (show d ≤ j-1 by omega) hX
    rw [hd, LieSubmodule.mem_bot] at he
    rw [he, map_zero, map_zero]
    exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective hs)

end Langlands.HarishChandra.Jacquet
