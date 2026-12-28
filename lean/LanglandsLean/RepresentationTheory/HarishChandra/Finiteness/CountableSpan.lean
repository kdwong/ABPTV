import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Countable.Basic

/-! # Countable dimension for finitely generated Lie algebra modules -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Words in a finite basis applied to finitely many generators suffice.

Blueprint: harish_chandra.countable_span
-/
theorem countable_span {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    [AddCommGroup V] [Module ℂ V] {σ : g →ₗ⁅ℂ⁆ End ℂ V}
    (h : IsFinitelyGeneratedLieAction σ) :
    ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  classical
  obtain ⟨s,hs,hg⟩ := (lie_generation_iff σ).mp h
  let b := finBasis ℂ g
  let _ := hs.fintype
  let w := fun a : List (Fin (finrank ℂ g)) × s ↦
    a.1.foldr (fun i v ↦ σ (b i) v) a.2.val
  let U := Submodule.span ℂ (Set.range w)
  refine ⟨Set.range w,Set.countable_range w,hg U ?_ ?_⟩
  · intro v hv
    exact Submodule.subset_span ⟨([],⟨v,hv⟩),rfl⟩
  intro X v hv
  have core (i) : σ (b i) v ∈ U := by
    change v ∈ Submodule.span ℂ (Set.range w) at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨l,u⟩,rfl⟩ := hv
      exact Submodule.subset_span ⟨(i::l,u),rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact U.smul_mem c hx
  change σ X v ∈ U
  rw [← b.sum_repr X,map_sum,LinearMap.sum_apply]
  exact U.sum_mem fun i _ ↦ by rw [map_smul,LinearMap.smul_apply]; exact U.smul_mem _ (core i)

end Langlands.HarishChandra
