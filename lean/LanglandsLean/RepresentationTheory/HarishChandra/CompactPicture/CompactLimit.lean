import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.SimpleAtInfinity
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction

/-! # An irreducibility criterion for operators at infinity on compact sections -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H V E M l : Type*} [Group K] [Group H] [Monoid M]
  [LieRing l] [LieAlgebra ℂ l] [Nontrivial V] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {G : ComplexAffineGroup K} {D : ComplexAffineGroup H} {i : H →* K}

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- It suffices to obtain the multipliers and the action on one fiber at infinity.

Blueprint: harish_chandra.compact_limit
-/
theorem irreducible_at_infinity (h : G.IsRational ρ) (hD : D.IsReductive)
    (hi : ∀ f, G.Regular f → D.Regular (f ∘ i))
    (q : IntertwiningMap (ρ.comp i) τ) (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (d : l →ₗ⁅ℂ⁆ End ℂ E) [(joint τ d).IsIrreducible]
    (π : ℂ → Representation ℂ M V) (hk : ∀ z k, ∃ m, ρ k = π z m)
    (hm : ∀ f : K → ℂ, G.Regular f → (∀ a k, f (i a * k) = f k) →
      ∃ A ∈ operatorsAtInfinity π, ∀ k v, q (ρ k (A 0 v)) = f k • q (ρ k v))
    (hl : ∀ Y, ∃ A ∈ operatorsAtInfinity π, ∃ c : ℂ, ∀ v, q (A 0 v) = d Y (q v) + c • q v) :
    (operatorsAtInfinity.action π 0).IsIrreducible := by
  have : Nontrivial (Subrepresentation (operatorsAtInfinity.action π 0)) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact ⟨⊥,⊤,fun he ↦ hx (show x ∈ (⊥ : Subrepresentation (operatorsAtInfinity.action π 0))
      from he.symm ▸ Submodule.mem_top)⟩
  constructor
  intro S
  have hS (A) (ha : A ∈ operatorsAtInfinity π) (w : V) (hw : w ∈ S) : A 0 w ∈ S :=
    S.apply_mem_toSubmodule ⟨A,ha⟩ hw
  let W : Subrepresentation ρ := ⟨S.toSubmodule,fun k v hv ↦ by
    refine hS (fun _ ↦ ρ k) ⟨polynomialOperators.constant _,?_⟩ _ hv
    intro t _ U x hx
    obtain ⟨m,he⟩ := hk t⁻¹ k
    rw [he]
    exact U.apply_mem_toSubmodule m hx⟩
  let T := W.toSubmodule.map q.toLinearMap
  have hK (a : H) : T ≤ T.comap (τ a) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨ρ (i a) w,W.apply_mem_toSubmodule (i a) hw,q.isIntertwining _ _ a w⟩
  have hL (Y : l) : T ≤ T.comap (d Y) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨A,ha,c,hc⟩ := hl Y
    refine ⟨A 0 w - c • w,W.toSubmodule.sub_mem (hS A ha w hw) (W.toSubmodule.smul_mem c hw),?_⟩
    change q (A 0 w - c • w) = d Y (q w)
    rw [map_sub,map_smul,hc,add_sub_cancel_right]
  rcases eq_bot_or_eq_top (stable T hK hL) with he|he
  · left
    refine bot_unique fun v hv ↦ hs _ fun k ↦ ?_
    have hq : q (ρ k v) ∈ stable T hK hL := ⟨_,W.apply_mem_toSubmodule k hv,rfl⟩
    rw [he] at hq
    exact hq
  right
  have hr : G.IsRational W.toRepresentation := by
    refine regularFunctions.rational W.toSubmodule.subtype W.toSubmodule.subtype_injective ?_
    intro w
    obtain ⟨U,hu,hU⟩ := h.1 w.val
    exact ⟨⟨U.toSubmodule,hU,fun k ↦ U.apply_mem_toSubmodule k hu⟩,h.2 w.val⟩
  have hw : W = ⊤ := by
    apply compact_generation h q hs W ((regularFunctions.rational_restriction i hi hr).semisimple hD)
    · intro x
      exact (show x ∈ stable T hK hL from he.symm ▸ Submodule.mem_top)
    · intro f hf hf' w hw
      obtain ⟨A,ha,hA⟩ := hm f hf hf'
      exact ⟨_,hS A ha w hw,fun k ↦ hA k w⟩
  exact Subrepresentation.toSubmodule_injective (congrArg
    (fun C : Subrepresentation ρ ↦ C.toSubmodule) hw)

end Langlands.HarishChandra.Parabolic
