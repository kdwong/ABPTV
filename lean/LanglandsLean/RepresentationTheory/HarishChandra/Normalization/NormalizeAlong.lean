import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong

/-! # Normalization on a set generic along a fixed direction -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra.IsRegularAlong

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω K g V W Z : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {π : Representation ℂ K Z}
  [AddCommGroup Ω] [Module ℂ Ω] {x : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W} {ε : Ω → g →ₗ⁅ℂ⁆ End ℂ Z}
  {G : ComplexAffineGroup K}
  {w : Ω}

/-- Constant identity family.

Blueprint: harish_chandra.normalize_along
-/
theorem identity : IsRegularAlong w x σ σ (IntertwiningMap.id (joint ρ (σ x))) :=
  ⟨Set.univ,fun _ ↦ by simp,IsRegularSpecialization.identity _ _ _ _⟩

/-- Intersect the generic sets before composing the two families.

Blueprint: harish_chandra.normalize_along
-/
theorem comp {F : Hom ρ (σ x) τ (δ x)} {T : Hom τ (δ x) π (ε x)}
    (ht : IsRegularAlong w x δ ε T) (hf : IsRegularAlong w x σ δ F)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha' : G.FiniteMultiplicities τ) :
    IsRegularAlong w x σ ε (T.comp F) := by
  obtain ⟨S,hs,hT⟩ := ht
  obtain ⟨D,hd,hF⟩ := hf
  exact ⟨_,hs.inter hd,(hT.restrict Set.inter_subset_left).comp
    (hF.restrict Set.inter_subset_right) hG hr ha'⟩

/-- Constant scalar normalization.

Blueprint: harish_chandra.normalize_along
-/
theorem smul {F : Hom ρ (σ x) τ (δ x)} (hf : IsRegularAlong w x σ δ F) (c : ℂ) :
    IsRegularAlong w x σ δ (c • F) := by
  obtain ⟨S,hs,hF⟩ := hf
  exact ⟨_,hs,hF.smul c⟩

/-- Normalize by prescribing the map from the initial module.

Blueprint: harish_chandra.normalize_along
-/
theorem normalize (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hr' : G.IsRational τ) (ha' : G.FiniteMultiplicities τ)
    (hσ : IsGenericAlong w {z | (joint ρ (σ z)).IsIrreducible})
    (hδ : IsGenericAlong w {z | (joint τ (δ z)).IsIrreducible})
    (hε : IsGenericAlong w {z | (joint π (ε z)).IsIrreducible})
    {F : Hom ρ (σ x) τ (δ x)} {H : Hom ρ (σ x) π (ε x)} {T : Hom τ (δ x) π (ε x)}
    (hF : IsRegularAlong w x σ δ F) (hH : IsRegularAlong w x σ ε H)
    (hT : IsRegularAlong w x δ ε T) (hn : H ≠ 0) (ht : T.comp F ≠ 0) :
    ∃! B : Hom τ (δ x) π (ε x), IsRegularAlong w x δ ε B ∧ B.comp F = H := by
  obtain ⟨c,hc⟩ := proportional hG hr ha hσ hε hH (hT.comp hF hG hr ha') ht
  let B := c • T
  have hB : B.comp F = H := (IntertwiningMap.smul_comp _ _ _ c T F).trans hc.symm
  have hb : B ≠ 0 := fun hz ↦ hn (hB.symm.trans (by rw [hz]; rfl))
  refine ⟨B,⟨hT.smul c,hB⟩,fun C hC ↦ ?_⟩
  obtain ⟨d,hd⟩ := proportional hG hr' ha' hδ hε hC.1 (hT.smul c) hb
  have h : C.comp F = H := hC.2
  change C = d • B at hd
  rw [hd,IntertwiningMap.smul_comp,hB] at h
  have hd' : d = 1 := smul_left_injective ℂ hn (h.trans (one_smul ℂ H).symm)
  rw [hd,hd',one_smul]

end Langlands.HarishChandra.IsRegularAlong
