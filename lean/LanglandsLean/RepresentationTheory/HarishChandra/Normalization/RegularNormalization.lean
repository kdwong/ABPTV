import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularMinors
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformTransport

/-! # Scalar normalization from a fixed initial parabolic -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra.IsRegularSpecialization

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω K g V W Z : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {π : Representation ℂ K Z}
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W} {ε : Ω → g →ₗ⁅ℂ⁆ End ℂ Z}
  {G : ComplexAffineGroup K}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}

/-- Normalize by prescribing the composite with a map from the initial module.

Blueprint: harish_chandra.regular_normalization
-/
theorem normalize (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hr' : G.IsRational τ) (ha' : G.FiniteMultiplicities τ)
    (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
    (hσ : ∀ z ∈ S, (joint ρ (σ z)).IsIrreducible)
    (hδ : ∀ z ∈ S, (joint τ (δ z)).IsIrreducible)
    (hε : ∀ z ∈ S, (joint π (ε z)).IsIrreducible)
    {F : Hom ρ (σ x) τ (δ x)} {H : Hom ρ (σ x) π (ε x)} {T : Hom τ (δ x) π (ε x)}
    (hF : IsRegularSpecialization R S x σ δ F)
    (hH : IsRegularSpecialization R S x σ ε H)
    (hT : IsRegularSpecialization R S x δ ε T)
    (hn : H ≠ 0) (he : eigenforms (joint π (ε x)) N u χ ≠ ⊥)
    (hf : Set.InjOn F.toLinearMap.dualMap (eigenforms (joint τ (δ x)) N u χ : Set _))
    (ht : Set.InjOn T.toLinearMap.dualMap (eigenforms (joint π (ε x)) N u χ : Set _)) :
    ∃! B : Hom τ (δ x) π (ε x), IsRegularSpecialization R S x δ ε B ∧
      Set.InjOn B.toLinearMap.dualMap (eigenforms (joint π (ε x)) N u χ : Set _) ∧
      B.comp F = H := by
  have htf := ne_zero_of_pullback _ (pullback_comp F T hf ht) he
  obtain ⟨c,hc⟩ := proportional hG hr ha hd hσ hε hH (hT.comp hF hG hr ha') htf
  have hne : c ≠ 0 := fun hz ↦ hn (by rw [hc,hz,zero_smul])
  let B := c • T
  have hB : B.comp F = H := (IntertwiningMap.smul_comp _ _ _ c T F).trans hc.symm
  have hb := pullback_smul T hne ht
  refine ⟨B,⟨hT.smul c,hb,hB⟩,fun C hC ↦ ?_⟩
  obtain ⟨d,hd⟩ := proportional hG hr' ha' hd hδ hε hC.1 (hT.smul c)
    (ne_zero_of_pullback B hb he)
  have h : C.comp F = H := hC.2.2
  change C = d • B at hd
  rw [hd,IntertwiningMap.smul_comp,hB] at h
  have hd' : d = 1 := smul_left_injective ℂ hn (h.trans (one_smul ℂ H).symm)
  rw [hd,hd',one_smul]

end Langlands.HarishChandra.IsRegularSpecialization
