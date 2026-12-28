import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryValue
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallNonzero

/-! # Nonzero specialized maps along reduced galleries -/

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

set_option maxHeartbeats 1000000 in
/-- At two opposite endpoints satisfying the simple quotient and
socle conditions, every gallery value is nonzero.

Blueprint: harish_chandra.gallery_nonzero
-/
theorem IsGalleryValue.nonzero [Finite ι] (h : IsGalleryValue α w x I σ δ T)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hc : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (hα : Function.Injective α) (hw : ∀ i, α i w = 1)
    (hσ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (σ z) d v)) ∈ 𝓟)
    (hδ : ∀ d v (a : Dual ℂ V), (fun z ↦ a (joint ρ (δ z) d v)) ∈ 𝓟)
    (L : Hom ρ (σ x) ρ (δ x))
    (hk : IsGreatest {C : Subrepresentation (joint ρ (σ x)) | C ≠ ⊤} (L.ker _ _))
    (hi : IsLeast {C : Subrepresentation (joint ρ (δ x)) | C ≠ ⊥} (L.range _ _))
    (hl : ∀ F : Hom ρ (σ x) ρ (δ x), ∃! c : ℂ, F = c • L) : T ≠ 0 := by
  obtain ⟨A,hA,he,hg⟩ := h
  intro hz
  apply hA.nonzero hG hr ha hc hα hw (fun z ↦ joint ρ (σ z)) (fun z ↦ joint ρ (δ z))
    hσ hδ L hk hi hl (Hom.group L) (fun _ ↦ rfl) (hg.mono ?_)
  · exact DFunLike.ext _ _ fun v ↦ (he v).trans (DFunLike.congr_fun hz v)
  · intro z hZ d v
    let F : Hom ρ (σ z) ρ (δ z) :=
      mkHom (A z).toLinearMap ((A z).isIntertwining _ _) hZ
    exact F.isIntertwining _ _ d v

end Langlands.HarishChandra
