import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeSource

/-! # Prescribing the long value of a standard system -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.IsStandardSystem

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (hd : IsStandardSystem ρ π C w x D)

include hd

set_option maxHeartbeats 1650000 in
/-- A specified long intertwiner fixes the normalization at the last chamber.

Blueprint: harish_chandra.prescribe_long
-/
theorem prescribe_long (s t : J₀) (hs : ∀ i, C s ⊆ C i)
    (hu : ∀ U : Hom ρ (π s x) ρ (π t x), ∃! a : ℂ, U = a • D s t)
    (U : Hom ρ (π s x) ρ (π t x)) (hn : U ≠ 0) (hz : s = t → ∀ v, U v = v) :
    ∃ T : ∀ i j, Hom ρ (π i x) ρ (π j x),
      IsStandardSystem ρ π C w x T ∧ T s t = U ∧ (∀ i, i ≠ t → T s i = D s i) ∧
      ∀ i j, C i ⊆ C j → ∀ W : Hom ρ (π i x) ρ (π j x),
        IsRegularAlong w x (π i) (π j) W → (W.comp (T s i) = T s j ↔ W = T i j) := by
  classical
  obtain ⟨a,ha,_⟩ := hu U
  have ha' : a ≠ 0 := fun h ↦ hn (by rw [ha,h,zero_smul])
  let c (i : J₀) := if i = t then a else (1 : ℂ)
  let B := fun i ↦ c i • D s i
  have he : B t = U := by simp [B,c,← ha]
  have hd' (i) (hi : i ≠ t) : B i = D s i := by simp [B,c,hi]
  have h₀ : B s = IntertwiningMap.id _ := by
    by_cases h : s = t
    · subst t
      rw [he]
      exact DFunLike.ext _ _ (hz rfl)
    · rw [hd' s h,hd.identity]
  have hb (i) : B i ≠ 0 ∧ IsRegularAlong w x (π s) (π i) (B i) := by
    obtain ⟨hm,hr,_⟩ := hd.regular s i (hs i)
    have hc : c i ≠ 0 := by
      unfold c
      split
      · exact ha'
      · exact one_ne_zero
    exact ⟨smul_ne_zero hc hm,hr.smul _⟩
  obtain ⟨T,hT,he',hw⟩ := hd.prescribe_source s hs B h₀ hb
  refine ⟨T,hT,(he' t).trans he,fun i hi ↦ (he' i).trans (hd' i hi),fun i j h W hW ↦ ?_⟩
  rw [he' i,he' j]
  exact hw i j h W hW

end Langlands.HarishChandra.IsStandardSystem
