import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemRescaling

/-! # Prescribing scalar normalizations from the initial chamber -/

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
  (s : J₀) (hs : ∀ i, C s ⊆ C i)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
  (hn : ∀ i, B s i ≠ 0)
  (hm : ∀ i j, C i ⊆ C j → B s j = (B i j).comp (B s i))
  (hb : ∀ i j, C i ⊆ C j → IsRegularAlong w x (π i) (π j) (B i j))

omit [AddCommGroup Ω] [Module ℂ Ω] in
private theorem comp_scaled (D : ∀ i j, Hom ρ (π i x) ρ (π j x)) {i j k : J₀} (d c : ℂ) :
    (d • D j k).comp (c • D i j) = (d*c) • (D j k).comp (D i j) := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  change d • D j k (c • D i j v) = (d*c) • D j k (D i j v)
  rw [map_smul,mul_smul]

include hd hs hn hm hb

/-- Only the identities starting at the initial chamber and the
normalization lines are needed to compare all scalars.

Blueprint: harish_chandra.system_scalars
-/
theorem scalars :
    ∃ c : J₀ → ℂ, c s = 1 ∧ (∀ i, c i ≠ 0) ∧
      ∀ i j, C i ⊆ C j → B i j = (c j / c i) • D i j := by
  choose c hc using fun i ↦ ((hd.regular s i (hs i)).2.2 (B s i) (hb s i (hs i))).exists
  have h₀ (i) : c i ≠ 0 := fun hz ↦ hn i (by rw [hc i,hz,zero_smul])
  have he (i j) (hij : C i ⊆ C j) (d : ℂ) (he : B i j = d • D i j) : c j = d * c i := by
    have hk := hm i j hij
    rw [he,hc j,hc i,comp_scaled,← hd.product s i j (hs i) hij] at hk
    exact smul_left_injective ℂ (hd.regular s j (hs j)).1 hk
  refine ⟨c,?_,h₀,fun i j hij ↦ ?_⟩
  · exact mul_right_cancel₀ (h₀ s) ((he s s (hs s) _ (hc s)).symm.trans (one_mul _).symm)
  · obtain ⟨d,hd'⟩ := ((hd.regular i j hij).2.2 _ (hb _ _ hij)).exists
    rw [he i j hij d hd',mul_div_cancel_right₀ _ (h₀ i)]
    exact hd'

/-- Compatible representatives of the regular lines themselves
satisfy all product identities and arise from a common rational cocycle.

Blueprint: harish_chandra.system_scalars
-/
theorem prescribe : IsStandardSystem ρ π C w x B := by
  obtain ⟨c,_,hc,h⟩ := hd.scalars s hs B hn hm hb
  exact hd.rescale c hc B h

end Langlands.HarishChandra.IsStandardSystem
