import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularCocycle
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong

/-! # Simultaneous rational families from varying sets of regularity -/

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


set_option maxHeartbeats 1100000 in
/-- The individual generic sets in a finite collection of regular
specializations can be combined to obtain one rational cocycle.

Blueprint: harish_chandra.along_cocycle
-/
theorem IsRegularAlong.rational_cocycle [Finite I]
    {G : ComplexAffineGroup K} (hG : G.IsReductive)
    (hr : ∀ i, G.IsRational (ρ i)) (ha : ∀ i, G.FiniteMultiplicities (ρ i))
    {u : Ω} (hs : ∀ i, IsGenericAlong u {z | (joint (ρ i) (σ i z)).IsIrreducible})
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (h : ∀ i j, r i j → T i j ≠ 0 ∧ IsRegularAlong u x (σ i) (σ j) (T i j))
    (p : I) (hp : ∀ i, r p i) (hm : ∀ i j, r i j → T p j = (T i j).comp (T p i)) :
    ∃ (U : Set Ω) (A : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
      (∀ y, ∀ f ∈ R, (∀ z ∈ U, f z = 0) → f y = 0) ∧ IsRationalCocycle σ U A ∧
      ∀ i j, r i j → HasOperatorValue R U x (A i j) (Hom.group (T i j)) := by
  classical
  have hex (i j) : ∃ S, IsGenericAlong u S ∧ (r i j →
      IsRegularSpecialization R S x (σ i) (σ j) (T i j)) := by
    by_cases hij : r i j
    · obtain ⟨S,hS,hT⟩ := (h i j hij).2
      exact ⟨S,hS,fun _ ↦ hT⟩
    exact ⟨Set.univ,fun _ ↦ by simp,fun ht ↦ (hij ht).elim⟩
  choose S hS hT using hex
  have hd := (IsGenericAlong.iInter hs).inter
    (IsGenericAlong.iInter fun i ↦ IsGenericAlong.iInter (hS i))
  exact IsRegularSpecialization.rational_cocycle (r := r) hG hr ha hd
    (fun i _ hz ↦ Set.mem_iInter.mp hz.1 i) T
    (fun i j hij ↦ ⟨(h i j hij).1,(hT i j hij).restrict fun _ hz ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 i) j⟩) p hp hm

end Langlands.HarishChandra
