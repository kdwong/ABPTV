import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Pullback by the coordinate of an adjacent wall -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ Ω ↦ (a : Ω → ℂ)))
local notation "L" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

/-- Pullback of polynomial functions along a linear form.

Blueprint: harish_chandra.line_pullback
-/
theorem polynomial_pullback (l : Dual ℂ Ω) (f : ℂ → ℂ) (hf : f ∈ L) :
    (f ∘ l) ∈ R := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact Algebra.subset_adjoin ⟨a.comp l,rfl⟩
  | algebraMap c => exact (R).algebraMap_mem c
  | add _ _ _ _ hf hg => exact (R).add_mem hf hg
  | mul _ _ _ _ hf hg => exact (R).mul_mem hf hg

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
  {x a : Ω} {l : Dual ℂ Ω}

/-- A line specialization gives a specialization over the full space.

Blueprint: harish_chandra.line_pullback
-/
theorem IsLineSpecialization.pullback {T : Hom ρ (σ (l x)) τ (δ (l x))}
    (h : IsLineSpecialization (l x) σ δ T) (ha : l a = 1) :
    ∃ S : Set Ω, IsGenericAlong a S ∧ IsRegularSpecialization R S x (σ ∘ l) (δ ∘ l) T := by
  obtain ⟨D,hd,F,hF,hT⟩ := h
  refine ⟨l ⁻¹' Dᶜ,?_,F ∘ l,fun z hz ↦ hF (l z) hz,fun v f ↦ ?_⟩
  · intro y
    have hinj : Function.Injective (fun t : ℂ ↦ l (y + t • a)) := by
      intro s t he
      simpa only [map_add,map_smul,ha,smul_eq_mul,mul_one,add_right_inj] using he
    exact (hd.preimage hinj).mono fun _ hz ↦ not_not.mp hz
  · obtain ⟨p,hp,q,hq,hx,he,hv⟩ := hT v f
    exact ⟨_,polynomial_pullback l p hp,_,polynomial_pullback l q hq,hx,
      fun z hz ↦ he (l z) hz,hv⟩

end Langlands.HarishChandra
