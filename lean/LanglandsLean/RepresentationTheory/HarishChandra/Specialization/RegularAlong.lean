import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Specialization on a set generic along a given direction -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ Ω ↦ (l : Ω → ℂ)))

/-- The parameter domain is allowed to depend on the representative.

Blueprint: harish_chandra.regular_along
-/
def IsRegularAlong (u x : Ω)
    (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V) (δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W)
    (T : Hom ρ (σ x) τ (δ x)) : Prop :=
  ∃ S : Set Ω, IsGenericAlong u S ∧ IsRegularSpecialization R S x σ δ T

/-- The common generic direction suffices for proportionality.

Blueprint: harish_chandra.regular_along
-/
theorem IsRegularAlong.proportional
    {u x : Ω} {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}
    {T U : Hom ρ (σ x) τ (δ x)}
    {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ)
    (hs : IsGenericAlong u {z | (joint ρ (σ z)).IsIrreducible})
    (hs' : IsGenericAlong u {z | (joint τ (δ z)).IsIrreducible})
    (ht : IsRegularAlong u x σ δ T) (hu : IsRegularAlong u x σ δ U)
    (hn : U ≠ 0) : ∃ c : ℂ, T = c • U := by
  obtain ⟨S,hS,hT⟩ := ht
  obtain ⟨D,hD,hU⟩ := hu
  have hd := (hS.inter hD).inter (hs.inter hs')
  exact IsRegularSpecialization.proportional hG hr ha (hd.dense x)
    (fun _ hz ↦ hz.2.1) (fun _ hz ↦ hz.2.2)
    (hT.restrict fun _ hz ↦ hz.1.1) (hU.restrict fun _ hz ↦ hz.1.2) hn

/-- Comparison with specialization in one parameter.

Blueprint: harish_chandra.regular_along
-/
theorem regular_along_one {x : ℂ} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
    {T : Hom ρ (σ x) τ (δ x)} :
    IsRegularAlong 1 x σ δ T ↔ IsLineSpecialization x σ δ T := by
  constructor
  · rintro ⟨S,hS,hT⟩
    refine ⟨Sᶜ,?_,by rw [compl_compl]; exact hT⟩
    exact (hS 0).mono fun t ht ↦ by simpa using (show t ∉ S from ht)
  · rintro ⟨D,hd,hT⟩
    refine ⟨Dᶜ,fun y ↦ ?_,hT⟩
    have hi : Function.Injective (fun z : ℂ ↦ y + z) := fun _ _ h ↦ add_left_cancel h
    exact (hd.preimage hi).mono fun t ht ↦ by simpa using ht

end Langlands.HarishChandra
