import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction

/-! # Irreducibility on one fibre of compact sections -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H V E l : Type*} [Group K] [Group H]
  [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {G : ComplexAffineGroup K} {D : ComplexAffineGroup H} {i : H →* K}

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero compact submodules stable under scalar multiplication
are full once their image at the identity is Levi stable.

Blueprint: harish_chandra.compact_fibre
-/
theorem full_of_fibre (h : G.IsRational ρ) (hD : D.IsReductive)
    (hi : ∀ f, G.Regular f → D.Regular (f ∘ i))
    (q : IntertwiningMap (ρ.comp i) τ) (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (d : l →ₗ⁅ℂ⁆ End ℂ E) [(joint τ d).IsIrreducible]
    (W : Subrepresentation ρ) (hne : ∃ v ∈ W, v ≠ 0)
    (hl : ∀ Y, ∀ v ∈ W, ∃ w ∈ W, q w = d Y (q v))
    (hm : ∀ f : K → ℂ, G.Regular f → (∀ a k, f (i a * k) = f k) →
      ∀ w ∈ W, ∃ u ∈ W, ∀ k, q (ρ k u) = f k • q (ρ k w)) : W = ⊤ := by
  let T := W.toSubmodule.map q.toLinearMap
  have hK (a : H) : T ≤ T.comap (τ a) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨ρ (i a) w,W.apply_mem_toSubmodule (i a) hw,q.isIntertwining _ _ a w⟩
  have hL (Y : l) : T ≤ T.comap (d Y) := by
    rintro _ ⟨w,hw,rfl⟩
    exact hl Y w hw
  rcases eq_bot_or_eq_top (stable T hK hL) with he|he
  · obtain ⟨v,hv,hv'⟩ := hne
    refine (hv' (hs _ fun k ↦ ?_)).elim
    have hq : q (ρ k v) ∈ stable T hK hL := ⟨_,W.apply_mem_toSubmodule k hv,rfl⟩
    rw [he] at hq
    exact hq
  have hr : G.IsRational W.toRepresentation := by
    refine regularFunctions.rational W.toSubmodule.subtype W.toSubmodule.subtype_injective ?_
    intro w
    obtain ⟨U,hu,hU⟩ := h.1 w.val
    exact ⟨⟨U.toSubmodule,hU,fun k ↦ U.apply_mem_toSubmodule k hu⟩,h.2 w.val⟩
  exact compact_generation h q hs W ((regularFunctions.rational_restriction i hi hr).semisimple hD)
    (fun x ↦ show x ∈ stable T hK hL from he.symm ▸ Submodule.mem_top) hm

end Langlands.HarishChandra.Parabolic
