import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue

/-! # Generic sets on parallel affine lines -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

/-- Each translate of the indicated direction meets the complement
at only countably many parameter values.

Blueprint: harish_chandra.generic_along
-/
def IsGenericAlong (a : Ω) (S : Set Ω) : Prop :=
  ∀ y, {t : ℂ | y + t • a ∉ S}.Countable

variable {a : Ω} {S T : Set Ω}

/-- Passing to a larger subset preserves genericity.

Blueprint: harish_chandra.generic_along
-/
theorem IsGenericAlong.mono (hs : IsGenericAlong a S) (h : S ⊆ T) :
    IsGenericAlong a T :=
  fun y ↦ (hs y).mono fun _ he ht ↦ he (h ht)

/-- Two generic conditions may be imposed simultaneously.

Blueprint: harish_chandra.generic_along
-/
theorem IsGenericAlong.inter (hs : IsGenericAlong a S) (ht : IsGenericAlong a T) :
    IsGenericAlong a (S ∩ T) := by
  intro y
  refine ((hs y).union (ht y)).mono fun z hz ↦ ?_
  exact or_iff_not_imp_left.mpr fun h ↦ fun h' ↦ hz ⟨not_not.mp h,h'⟩

/-- Countably many generic conditions may be imposed simultaneously.

Blueprint: harish_chandra.generic_along
-/
theorem IsGenericAlong.iInter {ι : Type*} [Countable ι] {D : ι → Set Ω}
    (h : ∀ i, IsGenericAlong a (D i)) : IsGenericAlong a (⋂ i, D i) := by
  intro y
  refine (Set.countable_iUnion fun i ↦ h i y).mono fun z hz ↦ ?_
  refine Set.mem_iUnion.mpr (not_forall.mp fun ht ↦ ?_)
  exact hz (Set.mem_iInter.mpr ht)

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ Ω ↦ (l : Ω → ℂ)))
local notation "L" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ ℂ ↦ (l : ℂ → ℂ)))

/-- Restricting an element of the polynomial algebra to an affine line.

Blueprint: harish_chandra.generic_along
-/
theorem polynomial_along (f : Ω → ℂ) (hf : f ∈ R) (y a : Ω) :
    (fun t : ℂ ↦ f (y + t • a)) ∈ L := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l,rfl⟩ := hf
    have ht : (fun t : ℂ ↦ t) ∈ L := Algebra.subset_adjoin ⟨LinearMap.id,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul]
    exact (L).add_mem ((L).algebraMap_mem (l y)) ((L).mul_mem ht ((L).algebraMap_mem (l a)))
  | algebraMap c => exact (L).algebraMap_mem c
  | add _ _ _ _ hf hg => exact (L).add_mem hf hg
  | mul _ _ _ _ hf hg => exact (L).mul_mem hf hg

/-- Every generic set in a fixed direction is Zariski dense.

Blueprint: harish_chandra.generic_along
-/
theorem IsGenericAlong.dense (h : IsGenericAlong a S) (x : Ω)
    (f : Ω → ℂ) (hf : f ∈ R) (hz : ∀ z ∈ S, f z = 0) : f x = 0 := by
  have he := zero_on_infinite_line (complement_infinite (h x)) 0 _
    (polynomial_along f hf x a) (fun _ ht ↦ hz _ (not_not.mp ht))
  simpa only [zero_smul,add_zero] using he

end Langlands.HarishChandra
