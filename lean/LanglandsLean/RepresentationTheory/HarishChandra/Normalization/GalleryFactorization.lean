import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryNonzero

/-! # Coherent factorization from two extreme chambers -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}

open Relation

set_option maxHeartbeats 1400000 in
/-- Existence of a normalized system using only one simple head
and one simple socle, both at the ends of the full interval.

Blueprint: harish_chandra.gallery_factorization
-/
theorem gallery_factorization [Finite ι] [Finite J₀] [DecidableEq ι]
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hc : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    {α : ι → Dual ℂ Ω} (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    (hπ : ∀ i, IsGenericAlong w {z | (joint ρ (π i z)).IsIrreducible})
    (hp : ∀ i j, C i ⊆ C j →
      ReflTransGen (fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1) i j)
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom ρ (π i x) ρ (π j x), IsGalleryValue α w x (C j \ C i) (π i) (π j) T)
    (s t : J₀) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
    (h₁ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (π s z) d v)) ∈ 𝓟)
    (h₂ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (π t z) d v)) ∈ 𝓟)
    (L : Hom ρ (π s x) ρ (π t x))
    (hk : IsGreatest {C : Subrepresentation (joint ρ (π s x)) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (joint ρ (π t x)) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : Hom ρ (π s x) ρ (π t x), ∃! c : ℂ, F = c • L) :
    ∃ D, IsStandardSystem ρ π C w x D := by
  obtain ⟨D,hD,hid,hm⟩ := gallery_normalization hG hr ha hw hπ
    (fun i j hij ↦ (gallery_interval hstep i j (hp i j hij)).2) s t hs ht
    (fun _ h ↦ h.nonzero hG hr ha hc hα hw h₁ h₂ L hk hi hl)
  exact ⟨D,hD,hid,hm,IsRegularAlong.rational_cocycle
    (ρ := fun _ ↦ ρ) (σ := π) (r := fun i j ↦ C i ⊆ C j) hG (fun _ ↦ hr) (fun _ ↦ ha)
    hπ D (fun i j hij ↦ ⟨(hD i j hij).1,(hD i j hij).2.1⟩) s hs
    (fun i j ↦ hm s i j (hs i))⟩

end Langlands.HarishChandra
