import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallProduct
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong

/-! # The value of an intertwining operator along a gallery -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {α : ι → Dual ℂ Ω} {x w : Ω} {I J : Finset ι}
  {A B : Ω → ρ.IntertwiningMap ρ}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {σ δ ε : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {T : Hom ρ (σ x) ρ (δ x)} {U : Hom ρ (δ x) ρ (ε x)}

/-- A product in distinct wall variables intertwines the two families
generically and specializes to the given simultaneous map.

Blueprint: harish_chandra.gallery_value
-/
def IsGalleryValue (α : ι → Dual ℂ Ω) (w x : Ω) (I : Finset ι)
    (σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V) (T : Hom ρ (σ x) ρ (δ x)) : Prop :=
  ∃ A : Ω → ρ.IntertwiningMap ρ, IsWallProduct α x I A ∧ (∀ v, A x v = T v) ∧
    IsGenericAlong w {z | ∀ X v, A z (σ z X v) = δ z X (A z v)}

namespace IsGalleryValue

/-- The value of the empty gallery.

Blueprint: harish_chandra.gallery_value
-/
theorem identity : IsGalleryValue α w x ∅ σ σ (IntertwiningMap.id (joint ρ (σ x))) :=
  ⟨_,IsWallProduct.identity,fun _ ↦ rfl,fun _ ↦ by simp⟩

/-- Galleries on disjoint wall sets concatenate.

Blueprint: harish_chandra.gallery_value
-/
theorem comp [DecidableEq ι] (h : IsGalleryValue α w x J δ ε U)
    (k : IsGalleryValue α w x I σ δ T) (hd : Disjoint I J) :
    IsGalleryValue α w x (I ∪ J) σ ε (U.comp T) := by
  obtain ⟨A,hA,he,hg⟩ := k
  obtain ⟨B,hB,hf,hi⟩ := h
  refine ⟨_,hA.comp hB hd,fun v ↦ ?_,(hg.inter hi).mono fun z hz ↦ ?_⟩
  · change B x (A x v) = U (T v)
    rw [he,hf]
  · intro X v
    change B z (A z (σ z X v)) = ε z X (B z (A z v))
    rw [hz.1,hz.2]

/-- Every gallery value is a regular specialization along w.

Blueprint: harish_chandra.gallery_value
-/
theorem regular (h : IsGalleryValue α w x I σ δ T)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hw : ∀ i, α i w = 1) : IsRegularAlong w x σ δ T := by
  obtain ⟨A,hA,he,hg⟩ := h
  obtain ⟨S,hS,_,hT⟩ := hA.regular hG hr ha hw
  refine ⟨_,hS.inter hg,A,fun _ hz ↦ hz.2,fun v f ↦ ?_⟩
  rw [← he v]
  exact hT.restrict Set.inter_subset_left v f

end IsGalleryValue

end Langlands.HarishChandra
