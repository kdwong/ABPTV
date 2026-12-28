import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RationalCocycle
import LanglandsLean.RepresentationTheory.HarishChandra.Families.DenseOpen
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SimultaneousOpen

/-! # One rational cocycle over a complex vector space -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {r : I → I → Prop} {x : Ω}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ Ω ↦ (a : Ω → ℂ)))

set_option maxHeartbeats 990000 in
/-- The dense set for the rational identities is common to all pairs.

Blueprint: harish_chandra.regular_cocycle
-/
theorem IsRegularSpecialization.rational_cocycle [Finite I]
    {G : ComplexAffineGroup K} (hG : G.IsReductive)
    (hr : ∀ i, G.IsRational (ρ i)) (ha : ∀ i, G.FiniteMultiplicities (ρ i))
    {S : Set Ω} {u : Ω} (hs : IsGenericAlong u S)
    (hi : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible)
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (h : ∀ i j, r i j → T i j ≠ 0 ∧ IsRegularSpecialization R S x (σ i) (σ j) (T i j))
    (p : I) (hp : ∀ i, r p i) (hm : ∀ i j, r i j → T p j = (T i j).comp (T p i)) :
    ∃ (U : Set Ω) (A : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
      (∀ y, ∀ f ∈ R, (∀ z ∈ U, f z = 0) → f y = 0) ∧ IsRationalCocycle σ U A ∧
      ∀ i j, r i j → HasOperatorValue R U x (A i j) (Hom.group (T i j)) := by
  obtain ⟨d,hd,hx,F,hF⟩ := simultaneous_open hi T h
  have he := hs.dense_open hd hx
  obtain ⟨A,hA,hT⟩ := IsRationalCocycle.of_simultaneous hG hr ha
    (he x) (fun i z hz ↦ hi i z hz.1) T p hp (fun i ↦ (h p i (hp i)).1) hm F hF
  exact ⟨_,A,he,hA,hT⟩

end Langlands.HarishChandra
