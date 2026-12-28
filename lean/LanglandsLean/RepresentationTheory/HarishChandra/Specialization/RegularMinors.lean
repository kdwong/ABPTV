import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter

/-! # Proportionality of regular specializations -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
  (ha : G.FiniteMultiplicities ρ)

include hG hr ha

/-- Two intertwiners between irreducible modules have vanishing minors.

Blueprint: harish_chandra.regular_minors
-/
theorem simple_minor {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
    [(joint ρ σ).IsIrreducible] [(joint τ δ).IsIrreducible]
    (T U : Hom ρ σ τ δ) (v w : V) (f l : Dual ℂ W) :
    f (T v) * l (U w) = f (U v) * l (T w) := by
  by_cases h : U = 0
  · rw [h]
    change f (T v) * l 0 = f 0 * l (T w)
    rw [map_zero,map_zero,mul_zero,zero_mul]
  have hb : Function.Bijective U :=
    ⟨(IsIrreducible.injective_or_eq_zero U).resolve_right h,
      (IsIrreducible.surjective_or_eq_zero U).resolve_right h⟩
  let a : Representation.Equiv (joint ρ σ) (joint τ δ) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective U.toLinearMap hb) U.isIntertwining'
  obtain ⟨c,hc⟩ := scalar_endomorphism hG hr ha (a.symm.toIntertwiningMap.comp T)
  have he (u : V) : T u = c • U u := by
    have h : a.symm (T u) = c • u := hc u
    exact (a.apply_symm_apply (T u)).symm.trans
      ((congrArg a h).trans (map_smul a _ _))
  rw [he,he,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

namespace IsRegularSpecialization

variable {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}
  {T U : Hom ρ (σ x) τ (δ x)}
  (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
  (hσ : ∀ z ∈ S, (joint ρ (σ z)).IsIrreducible)
  (hδ : ∀ z ∈ S, (joint τ (δ z)).IsIrreducible)

include hd hσ hδ

/-- The minor identity persists even when the special fiber is reducible.

Blueprint: harish_chandra.regular_minors
-/
theorem minor (hT : IsRegularSpecialization R S x σ δ T)
    (hU : IsRegularSpecialization R S x σ δ U) (v w : V) (f l : Dual ℂ W) :
    f (T v) * l (U w) = f (U v) * l (T w) := by
  obtain ⟨A,hA,ht⟩ := hT
  obtain ⟨B,hB,hu⟩ := hU
  refine ((ht v f).mul (hu w l)).unique (((hu v f).mul (ht w l)).congr ?_) hd
  intro z hz
  have := hσ z hz
  have := hδ z hz
  exact simple_minor (τ := τ) (σ := σ z) (δ := δ z) hG hr ha
    (mkHom (B z).toLinearMap ((B z).isIntertwining _ _) (hB z hz))
    (mkHom (A z).toLinearMap ((A z).isIntertwining _ _) (hA z hz)) v w f l

/-- All regular specializations are proportional to any nonzero one.

Blueprint: harish_chandra.regular_minors
-/
theorem proportional (hT : IsRegularSpecialization R S x σ δ T)
    (hU : IsRegularSpecialization R S x σ δ U) (hn : U ≠ 0) : ∃ c : ℂ, T = c • U := by
  obtain ⟨w,l,hl⟩ : ∃ w, ∃ l : Dual ℂ W, l (U w) ≠ 0 := by
    by_contra! h
    exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (h w))
  refine ⟨l (T w) / l (U w),DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  change f (T v - (l (T w) / l (U w)) • U v) = 0
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff hl,mul_comm (l (T w))]
  exact minor hG hr ha hd hσ hδ hT hU v w f l

end IsRegularSpecialization

end Langlands.HarishChandra
