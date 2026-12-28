import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalLinearSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Polynomial families of spanning sets -/

noncomputable section

open Module

namespace Langlands.HarishChandra

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

/-- The failure of separation is confined to finitely many points of a line.

Blueprint: harish_chandra.generic_span
-/
theorem finite_exceptional_kernel (l : ι → ℂ → Dual ℂ E)
    (hl : ∀ i x, (fun z ↦ l i z x) ∈ R) (z₀ : ℂ)
    (h₀ : ∀ x, (∀ i, l i z₀ x = 0) → x = 0) :
    {z | ∃ x : E, x ≠ 0 ∧ ∀ i, l i z x = 0}.Finite := by
  classical
  let S := {z | ∃ x : E, x ≠ 0 ∧ ∀ i, l i z x = 0}
  have ex (z : ℂ) : ∃ x : E, z ∈ S → x ≠ 0 ∧ ∀ i, l i z x = 0 := by
    by_cases hz : z ∈ S
    · obtain ⟨x,hx⟩ := hz
      exact ⟨x,fun _ ↦ hx⟩
    · exact ⟨0,fun h ↦ (hz h).elim⟩
  choose v hv using ex
  have hf (f : Dual ℂ E) : {z ∈ S | f (v z) ≠ 0}.Finite := by
    obtain ⟨p,hp,q,_,hn,he⟩ := rational_linear_system R S z₀ l hl h₀ (fun _ ↦ 0)
      (fun _ ↦ (R).zero_mem) (fun _ ↦ 0) v
      (fun z hz i ↦ by rw [(hv z hz).2 i,mul_zero])
      (fun _ ↦ f) (fun x ↦ (R).algebraMap_mem (f x))
    by_contra h
    refine hn (zero_on_infinite_line h z₀ _ hp fun z hz ↦ ?_)
    exact (mul_eq_zero.mp ((he z hz.1).trans (mul_zero _))).resolve_right hz.2
  let b := finBasis ℂ E
  refine (Set.finite_iUnion (fun i ↦ hf (b.coord i))).subset ?_
  intro z hz
  by_contra hh
  apply (hv z hz).1
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  rw [map_zero,Finsupp.zero_apply]
  exact Classical.byContradiction fun hi ↦ hh (Set.mem_iUnion.mpr ⟨i,hz,hi⟩)

/-- Spanning is a generic property on the line.

Blueprint: harish_chandra.generic_span
-/
theorem generic_span (v : ι → ℂ → E)
    (hv : ∀ i (l : Dual ℂ E), (fun z ↦ l (v i z)) ∈ R) (z₀ : ℂ)
    (h₀ : ∀ l : Dual ℂ E, (∀ i, l (v i z₀) = 0) → l = 0) :
    {z | Submodule.span ℂ (Set.range fun i ↦ v i z) ≠ ⊤}.Finite := by
  refine (finite_exceptional_kernel (fun i z ↦ Dual.eval ℂ E (v i z)) hv z₀ h₀).subset ?_
  intro z hz
  let U := Submodule.span ℂ (Set.range fun i ↦ v i z)
  have hn : U.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hz
  obtain ⟨l,hl,hl'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨l,hl',fun i ↦ (Submodule.mem_dualAnnihilator _).mp hl _
    (Submodule.subset_span (Set.mem_range_self i))⟩

end Langlands.HarishChandra
