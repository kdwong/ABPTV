import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakValues
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeAlong

/-! # Weak limits against the finite dual of the inducing representation -/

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


variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] {x u : Ω}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W}

variable {H l E : Type*} [Group H] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] {Q : HarishChandraPair H l}
  {η : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  (hη : IsGKModule Q η d) (q : W →ₗ[ℂ] E)
  (hq : ∀ w, (∀ k, q (τ k w) = 0) → w = 0)

set_option quotPrecheck false
local notation "F" => (finitePart η.dual).toSubmodule

include hη hq

/-- Compact translates of the evaluation and finite duality separate maps.

Blueprint: harish_chandra.weak_levi_value
-/
theorem separates_levi_values (T : ρ.IntertwiningMap τ)
    (h : ∀ v (f : F), f.val (q (T v)) = 0) : T = 0 := by
  refine DFunLike.ext _ _ fun v ↦ hq (T v) (fun k ↦ ?_)
  rw [← T.isIntertwining]
  by_contra he
  obtain ⟨f,hf,_⟩ := exists_dual_annihilator hη ⊥
    (x := q (T (ρ k v))) (fun h₀ ↦ he h₀)
  exact hf (h _ f)

include hG hr ha

set_option maxHeartbeats 1600000 in
/-- Existence and uniqueness from weak limits. The value at the parameter
is recovered from scalar tests and is a nonzero regular intertwiner.

Blueprint: harish_chandra.weak_levi_value
-/
theorem IsRegularAlong.weak_levi_value
    (hs : IsGenericAlong u {z | (joint ρ (σ z)).IsIrreducible})
    (hd : IsGenericAlong u {z | (joint τ (δ z)).IsIrreducible})
    {T : Hom ρ (σ x) τ (δ x)} (h : IsRegularAlong u x σ δ T) (hn : T ≠ 0)
    (U : Set ℂ) (hu : ∀ C : Set ℂ, C.Countable → (𝓝[U \ C] (0 : ℂ)).NeBot)
    (B : ℂ → ρ.IntertwiningMap τ) (L : V → F → ℂ)
    (hb : ∀ᶠ t in 𝓝[U] 0, ∀ X v, B t (σ (x + t • u) X v) = δ (x + t • u) X (B t v))
    (hl : ∀ v (f : F), Tendsto (fun t ↦ f.val (q (B t v))) (𝓝[U] 0) (𝓝 (L v f)))
    (hL : ∃ v f, L v f ≠ 0) :
    ∃ R : Hom ρ (σ x) τ (δ x), R ≠ 0 ∧ IsRegularAlong u x σ δ R ∧
      (∀ v (f : F), f.val (q (R v)) = L v f) ∧
      ∀ R' : Hom ρ (σ x) τ (δ x), (∀ v (f : F), f.val (q (R' v)) = L v f) → R' = R := by
  have h₀ : ∃ v, ∃ f : F, f.val (q (T v)) ≠ 0 := by
    by_contra! he
    have hz := separates_levi_values hη q hq (Hom.group T) he
    exact hn (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun hz v)
  obtain ⟨c,hc,_⟩ := h.weak_value hG hr ha hs hd (fun f : F ↦ f.val.comp q) h₀ U hu B L hb hl
  have he (v) (f : F) : f.val (q ((c • T) v)) = L v f := by
    change f.val (q (c • T v)) = L v f
    rw [map_smul,map_smul,smul_eq_mul,hc]
    rfl
  refine ⟨c • T,?_,h.smul c,he,fun R' h' ↦ ?_⟩
  · obtain ⟨v,f,hv⟩ := hL
    intro hz
    apply hv
    rw [← he,hz]
    change f.val (q 0) = 0
    rw [map_zero,map_zero]
  have hz := separates_levi_values hη q hq (Hom.group (R' - c • T)) (by
    intro v f
    change f.val (q (R' v - (c • T) v)) = 0
    rw [map_sub,map_sub,h',he,sub_self])
  exact sub_eq_zero.mp (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun hz v)

end Langlands.HarishChandra
