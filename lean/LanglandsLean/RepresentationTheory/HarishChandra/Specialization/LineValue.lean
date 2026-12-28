import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularMinors
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SpectralLine
import Mathlib.Analysis.Complex.Cardinality

/-! # Regular specializations on a complex parameter line -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

/-- Removing a countable set from the complex line leaves infinitely many points.

Blueprint: harish_chandra.line_value
-/
theorem complement_infinite {s : Set ℂ} (h : s.Countable) : sᶜ.Infinite := by
  intro he
  exact not_countable_complex (by simpa only [Set.union_compl_self] using h.union he.countable)

/-- Restriction of the family preserves specialization.

Blueprint: harish_chandra.line_value
-/
theorem IsRegularSpecialization.restrict {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)}
    {S D : Set Ω} {x : Ω}
    {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}
    {T : Hom ρ (σ x) τ (δ x)}
    (h : IsRegularSpecialization R S x σ δ T) (hd : D ⊆ S) :
    IsRegularSpecialization R D x σ δ T := by
  obtain ⟨A,ha,hu⟩ := h
  refine ⟨A,fun z hz ↦ ha z (hd hz),fun v f ↦ ?_⟩
  obtain ⟨p,hp,q,hq,hx,he,hv⟩ := hu v f
  exact ⟨p,hp,q,hq,hx,fun z hz ↦ he z (hd hz),hv⟩

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

/-- Specialization of a rational family on the complement of a countable set.

Blueprint: harish_chandra.line_value
-/
def IsLineSpecialization (x : ℂ)
    (σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V) (δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W)
    (T : Hom ρ (σ x) τ (δ x)) : Prop :=
  ∃ D : Set ℂ, D.Countable ∧ IsRegularSpecialization R Dᶜ x σ δ T

variable {x : ℂ} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
  {T U : Hom ρ (σ x) τ (δ x)}

/-- Constant rescaling preserves the line.

Blueprint: harish_chandra.line_value
-/
theorem IsLineSpecialization.smul (h : IsLineSpecialization x σ δ T) (c : ℂ) :
    IsLineSpecialization x σ δ (c • T) := by
  obtain ⟨D,hd,ht⟩ := h
  exact ⟨D,hd,ht.smul c⟩

/-- The specialization line remains unique across different exceptional sets.

Blueprint: harish_chandra.line_value
-/
theorem IsLineSpecialization.proportional {G : ComplexAffineGroup K}
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hs : {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable)
    (hd : {z | ¬(joint τ (δ z)).IsIrreducible}.Countable)
    (ht : IsLineSpecialization x σ δ T) (hu : IsLineSpecialization x σ δ U)
    (hn : U ≠ 0) : ∃ c : ℂ, T = c • U := by
  obtain ⟨A,hA,h₁⟩ := ht
  obtain ⟨B,hB,h₂⟩ := hu
  have h := complement_infinite ((hA.union hB).union (hs.union hd))
  exact IsRegularSpecialization.proportional hG hr ha (zero_on_infinite_line h x)
    (fun _ hz ↦ Classical.byContradiction fun he ↦ hz (.inr (.inl he)))
    (fun _ hz ↦ Classical.byContradiction fun he ↦ hz (.inr (.inr he)))
    (h₁.restrict fun _ hz h ↦ hz (.inl (.inl h)))
    (h₂.restrict fun _ hz h ↦ hz (.inl (.inr h))) hn

end Langlands.HarishChandra
