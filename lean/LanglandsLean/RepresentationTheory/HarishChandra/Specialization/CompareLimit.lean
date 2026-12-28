import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakValues

/-! # Agreement with coefficientwise continuous families -/

noncomputable section

open Filter Topology
open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : G.IsRational ρ)
  (ha : G.FiniteMultiplicities ρ)

include hG hr ha

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {x u : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}

set_option maxHeartbeats 850000 in
/-- Continuity of scalar coefficients on a single line identifies
the specialization even at a reducibility point.

Blueprint: harish_chandra.compare_limit
-/
theorem IsRegularAlong.compare_limit
    (hs : IsGenericAlong u {z | (joint ρ (σ z)).IsIrreducible})
    (hd : IsGenericAlong u {z | (joint τ (δ z)).IsIrreducible})
    {T : Hom ρ (σ x) τ (δ x)} (h : IsRegularAlong u x σ δ T) (hn : T ≠ 0)
    (B : ℂ → ρ.IntertwiningMap τ) (U : Hom ρ (σ x) τ (δ x))
    (hb : ∀ᶠ t in 𝓝 0, ∀ X v, B t (σ (x + t • u) X v) = δ (x + t • u) X (B t v))
    (hl : ∀ v (f : Dual ℂ W), Tendsto (fun t ↦ f (B t v)) (𝓝 0) (𝓝 (f (U v)))) :
    ∃! c : ℂ, U = c • T := by
  obtain ⟨w,l,h₀⟩ : ∃ w, ∃ l : Dual ℂ W, l (T w) ≠ 0 := by
    by_contra! hz
    exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hz w))
  have h₁ (C : Set ℂ) (hc : C.Countable) : (𝓝[Set.univ \ C] (0 : ℂ)).NeBot := by
    rw [show Set.univ \ C = Cᶜ by ext; simp]
    exact mem_closure_iff_nhdsWithin_neBot.mp ((hc.dense_compl ℂ) _)
  obtain ⟨c,hc,_⟩ := h.weak_value hG hr ha hs hd (fun f : Dual ℂ W ↦ f)
    ⟨w,l,h₀⟩ Set.univ h₁ B (fun v f ↦ f (U v)) (by simpa only [nhdsWithin_univ] using hb)
    (by simpa only [nhdsWithin_univ] using hl)
  have he : U = c • T := by
    refine DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp ?_
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    change f (U v - c • T v) = 0
    rw [map_sub,map_smul,smul_eq_mul,hc,sub_self]
  exact ⟨_,he,fun _ he' ↦ smul_left_injective ℂ hn (he'.symm.trans he)⟩

end Langlands.HarishChandra
