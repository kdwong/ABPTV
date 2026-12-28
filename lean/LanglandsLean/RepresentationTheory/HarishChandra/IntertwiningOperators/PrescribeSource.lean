import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemRescaling

/-! # Prescribing the values out of the initial chamber -/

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

set_option maxHeartbeats 1750000 in
/-- Regular values out of the initial chamber determine every increasing value.

Blueprint: harish_chandra.prescribe_source
-/
theorem prescribe_source (s : J₀) (hs : ∀ i, C s ⊆ C i)
    (B : ∀ i, Hom ρ (π s x) ρ (π i x)) (h₀ : B s = IntertwiningMap.id _)
    (hb : ∀ i, B i ≠ 0 ∧ IsRegularAlong w x (π s) (π i) (B i)) :
    ∃ T : ∀ i j, Hom ρ (π i x) ρ (π j x),
      IsStandardSystem ρ π C w x T ∧ (∀ i, T s i = B i) ∧
      ∀ i j, C i ⊆ C j → ∀ U : Hom ρ (π i x) ρ (π j x),
        IsRegularAlong w x (π i) (π j) U → (U.comp (B i) = B j ↔ U = T i j) := by
  have h (i) : ∃ c : ℂ, c ≠ 0 ∧ B i = c • D s i := by
    obtain ⟨c,hc,_⟩ := (hd.regular s i (hs i)).2.2 _ (hb i).2
    exact ⟨c,fun he ↦ (hb i).1 (by rw [hc,he,zero_smul]),hc⟩
  choose c hc he using h
  have h₁ : c s = 1 := smul_left_injective ℂ (hd.regular s s (hs s)).1 (by
    change c s • D s s = (1 : ℂ) • D s s
    rw [← he,h₀,one_smul,hd.identity])
  let T := fun i j ↦ (c j / c i) • D i j
  have hT := hd.rescale c hc T (fun _ _ _ ↦ rfl)
  have he' (i) : T s i = B i := by
    dsimp only [T]
    rw [h₁,div_one,he]
  refine ⟨T,hT,he',fun i j hij U hu ↦ ?_⟩
  have hprod : (T i j).comp (B i) = B j := by
    rw [← he',← he',← hT.product s i j (hs i) hij]
  refine ⟨fun H ↦ ?_,fun e ↦ e.symm ▸ hprod⟩
  obtain ⟨a,ha,_⟩ := (hT.regular i j hij).2.2 U hu
  have hₐ : a = 1 := by
    apply smul_left_injective ℂ (hb j).1
    change a • B j = (1 : ℂ) • B j
    rw [one_smul,← hprod]
    have hh : a • (T i j).comp (B i) = U.comp (B i) := by rw [ha]; rfl
    exact hh.trans (H.trans hprod.symm)
  rw [ha,hₐ,one_smul]

end Langlands.HarishChandra.IsStandardSystem
