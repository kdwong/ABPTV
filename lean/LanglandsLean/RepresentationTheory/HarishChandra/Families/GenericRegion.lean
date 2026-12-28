import LanglandsLean.RepresentationTheory.HarishChandra.Families.ParallelLines
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Generic properties in every translate of a grading direction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {ν : Ω → LieCharacter ℂ l} {a : l}


variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}

  [HasCentralRadical ℂ g] {u : Ω}
  (L : IsGradingLine e a (fun t : ℂ ↦ ν (t • u))) (ho : Opposite A B a)
  (hν : ∀ Y, ∃ b : Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = b z)

include L ho hν

set_option maxHeartbeats 1600000 in
/-- Generic simplicity on every parallel line in every chamber.

Blueprint: harish_chandra.generic_region
-/
theorem IsCompactFamily.simple_region {r r' : Type*}
    [LieRing r] [LieAlgebra ℂ r] [LieRing r'] [LieAlgebra ℂ r']
    {C : Splitting e r} {D : Splitting e r'} {c : l}
    (h : IsCompactFamily P C.j C.r ν (fun _ ↦ d) σ q)
    (hc : Opposite C D c) (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
    (ha : Q.group.FiniteMultiplicities τ) :
    IsGenericAlong u {z | (joint ρ (σ z)).IsIrreducible} := by
  have := P.finite
  have h₀ (Y : l) : ⁅e.b a,e.b Y⁆ = 0 := by rw [← e.b.map_lie,ho.central,map_zero]
  intro y
  let f := fun t : ℂ ↦ y + t • u
  have ht := L.translate hν y
  have hu := h.pullback f
  have he : ∀ Y, killingForm ℂ g (e.b a) (C.j Y) = ν (f 1) (C.r Y) - ν (f 0) (C.r Y) :=
    hc.parameter (ν := ν ∘ f) (h₀ _) ht.slope
  exact hu.generic_induction_of_countable ht.affine he ht.compact hτ ha
    (h.countable hτ 0) (L.coordinates ho) fun Y ↦
    killing_quadratic P (e.b a) ho.semisimple _ (h₀ Y)

set_option maxHeartbeats 1600000 in
/-- Nonzero maps on a common compact space in several parameters.

Blueprint: harish_chandra.generic_region
-/
theorem IsCompactFamily.opposite_region [HasCentralRadical ℂ l]
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
    (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
    (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ) :
    IsGenericAlong u {z | ∃ T : Hom ρ (σ z) ρ (δ z), T ≠ 0} := by
  have := P.finite
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  intro y
  let f := fun t : ℂ ↦ y + t • u
  have ht := L.translate hν y
  have hη := ho.killing_direction (ν := ν ∘ f) ht.slope ht.compact
  obtain ⟨S,hS,hT⟩ := (h.pullback f).generic_opposite_of_countable (h'.pullback f)
    ht.affine ho hη hτ ha (h.countable hτ 0)
  exact hS.mono fun z hz ↦ Classical.byContradiction fun he ↦ hz (hT z he)

end Langlands.HarishChandra.Parabolic
