import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularPaths
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularNormalization

/-! # Simultaneous normalization on all oriented intervals -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module Relation

namespace Langlands.HarishChandra.IsRegularSpecialization

attribute [local instance 100] LieRing.ofAssociativeRing

open Jacquet

variable {Ω I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : ∀ i, G.IsRational (ρ i))
  (ha : ∀ i, G.FiniteMultiplicities (ρ i))
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
  {r : I → I → Prop}
  (hstep : ∀ i j, r i j → ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x),
    IsRegularSpecialization R S x (σ i) (σ j) T ∧
    Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _))

include hG hr ha hstep

set_option maxHeartbeats 800000 in
/-- Nonzero regular specializations admit coherent scalar normalizations
on every oriented interval, even at reducibility parameters.

Blueprint: harish_chandra.coherent_specialization
-/
theorem coherent (p q : I) (hp : ∀ i, ReflTransGen r p i) (hq : ∀ i, ReflTransGen r i q)
    (he : eigenforms (joint (ρ q) (σ q x)) N u χ ≠ ⊥)
    (hd : ∀ t ∈ R, (∀ z ∈ S, t z = 0) → t x = 0)
    (hs : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible) :
    ∃ B : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x),
      (∀ i j, ReflTransGen r i j → B i j ≠ 0 ∧ IsRegularSpecialization R S x (σ i) (σ j) (B i j) ∧
        Set.InjOn (B i j).toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _) ∧
        ∀ U : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularSpecialization R S x (σ i) (σ j) U →
          ∃! c : ℂ, U = c • B i j) ∧
      (∀ i, B i i = IntertwiningMap.id _) ∧
      ∀ i j k, ReflTransGen r i j → ReflTransGen r j k → B i k = (B j k).comp (B i j) := by
  classical
  let D := fun i ↦ eigenforms (joint (ρ i) (σ i x)) N u χ
  have hn (i : I) : D i ≠ ⊥ := by
    obtain ⟨T,_,ht⟩ := path hG hr ha hstep (hq i)
    exact eigenforms_of_injection T ht he
  choose F hF hi using fun i ↦ path hG hr ha hstep (hp i)
  let good (i j : I) (B : Hom (ρ i) (σ i x) (ρ j) (σ j x)) :=
    IsRegularSpecialization R S x (σ i) (σ j) B ∧
    Set.InjOn B.toLinearMap.dualMap (D j : Set _) ∧ B.comp (F i) = F j
  have hex (i j : I) : ∃ B, ReflTransGen r i j →
      good i j B ∧ ∀ C, good i j C → C = B := by
    by_cases h : ReflTransGen r i j
    · obtain ⟨T,ht,hit⟩ := path hG hr ha hstep h
      obtain ⟨B,hB,hb⟩ := normalize hG (hr p) (ha p) (hr i) (ha i)
        hd (hs p) (hs i) (hs j) (hF i) (hF j) ht
        (ne_zero_of_pullback _ (hi j) (hn j)) (hn j) (hi i) hit
      exact ⟨B, fun _ ↦ ⟨hB,hb⟩⟩
    · exact ⟨0,fun h' ↦ (h h').elim⟩
  choose B hb using hex
  refine ⟨B,fun i j h ↦ ?_,fun i ↦ ?_,fun i j k hij hjk ↦ ?_⟩
  · obtain ⟨hB,ht,_⟩ := (hb i j h).1
    have hne := ne_zero_of_pullback _ ht (hn j)
    refine ⟨hne,hB,ht,fun U hu ↦ ?_⟩
    obtain ⟨c,hc⟩ := proportional hG (hr i) (ha i) hd (hs i) (hs j) hu hB hne
    exact ⟨c,hc,fun _ hu ↦ smul_left_injective ℂ hne (hu.symm.trans hc)⟩
  · exact ((hb i i .refl).2 _ ⟨identity _ _ _ _,fun _ _ _ _ h ↦ h,rfl⟩).symm
  · obtain ⟨h₁,h₂,h₃⟩ := (hb i j hij).1
    obtain ⟨h₄,h₅,h₆⟩ := (hb j k hjk).1
    symm
    apply (hb i k (hij.trans hjk)).2
    refine ⟨h₄.comp h₁ hG (hr i) (ha j),pullback_comp _ _ h₂ h₅,?_⟩
    change (B j k).comp ((B i j).comp (F i)) = F k
    rw [h₃,h₆]

end Langlands.HarishChandra.IsRegularSpecialization
