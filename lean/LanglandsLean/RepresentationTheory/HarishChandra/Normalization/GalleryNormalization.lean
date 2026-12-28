import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.GalleryIntervals
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeAlong

/-! # Coherent normalizations from nonvanishing of complete galleries -/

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

variable {J₀ : Type*} [DecidableEq ι] {C : J₀ → Finset ι}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}

set_option maxHeartbeats 1550000 in
/-- The normalization can be imposed simultaneously on all intervals,
using nonvanishing only for galleries between the extreme chambers.

Blueprint: harish_chandra.gallery_normalization
-/
theorem gallery_normalization
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hw : ∀ i, α i w = 1)
    (hπ : ∀ i, IsGenericAlong w {z | (joint ρ (π i z)).IsIrreducible})
    (h : ∀ i j, C i ⊆ C j → ∃ T : Hom ρ (π i x) ρ (π j x),
      IsGalleryValue α w x (C j \ C i) (π i) (π j) T)
    (s t : J₀) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
    (hn : ∀ T : Hom ρ (π s x) ρ (π t x), IsGalleryValue α w x (C t \ C s) (π s) (π t) T →
      T ≠ 0) :
    ∃ B : ∀ i j, Hom ρ (π i x) ρ (π j x),
      (∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsRegularAlong w x (π i) (π j) (B i j) ∧
        ∀ U : Hom ρ (π i x) ρ (π j x), IsRegularAlong w x (π i) (π j) U →
          ∃! c : ℂ, U = c • B i j) ∧
      (∀ i, B i i = IntertwiningMap.id _) ∧
      ∀ i j k, C i ⊆ C j → C j ⊆ C k → B i k = (B j k).comp (B i j) := by
  classical
  have hne := gallery_interval_nonzero h s t hs ht hn
  choose F hF using fun i ↦ h s i (hs i)
  let good (i j : J₀) (B : Hom ρ (π i x) ρ (π j x)) :=
    IsRegularAlong w x (π i) (π j) B ∧ B.comp (F i) = F j
  have hex (i j : J₀) : ∃ B, C i ⊆ C j →
      good i j B ∧ ∀ U, good i j U → U = B := by
    by_cases hij : C i ⊆ C j
    · obtain ⟨T,hT⟩ := h i j hij
      obtain ⟨B,hB,hb⟩ := IsRegularAlong.normalize hG hr ha hr ha (hπ s) (hπ i) (hπ j)
        ((hF i).regular hG hr ha hw) ((hF j).regular hG hr ha hw) (hT.regular hG hr ha hw)
        (hne s j (hs j) _ (hF j)) (hne s j (hs j) _ (hT.interval_comp (hs i) hij (hF i)))
      exact ⟨B,fun _ ↦ ⟨hB,hb⟩⟩
    exact ⟨0,fun h ↦ (hij h).elim⟩
  choose B hb using hex
  refine ⟨B,fun i j hij ↦ ?_,fun i ↦ ?_,fun i j k hij hjk ↦ ?_⟩
  · obtain ⟨hB,he⟩ := (hb i j hij).1
    have h₀ : B i j ≠ 0 := by
      intro hz
      apply hne s j (hs j) _ (hF j)
      rw [← he,hz]
      rfl
    refine ⟨h₀,hB,fun U hu ↦ ?_⟩
    obtain ⟨c,hc⟩ := IsRegularAlong.proportional hG hr ha (hπ i) (hπ j) hu hB h₀
    exact ⟨c,hc,fun _ he ↦ smul_left_injective ℂ h₀ (he.symm.trans hc)⟩
  · exact ((hb i i (Finset.Subset.refl _)).2 _ ⟨IsRegularAlong.identity,rfl⟩).symm
  · obtain ⟨h₁,h₂⟩ := (hb i j hij).1
    obtain ⟨h₃,h₄⟩ := (hb j k hjk).1
    symm
    apply (hb i k (hij.trans hjk)).2
    refine ⟨h₃.comp h₁ hG hr ha,?_⟩
    change (B j k).comp ((B i j).comp (F i)) = F k
    rw [h₂,h₄]

end Langlands.HarishChandra
