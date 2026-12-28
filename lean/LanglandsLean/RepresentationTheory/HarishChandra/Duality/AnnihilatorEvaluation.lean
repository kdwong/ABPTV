import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import Mathlib.RepresentationTheory.Irreducible

/-! # Evaluation on the annihilator of a proper submodule -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "D" => (joint (dual ρ) (dualLie h))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A nonzero annihilator evaluates onto an irreducible target.

Blueprint: harish_chandra.annihilator_evaluation
-/
theorem annihilator_evaluation {B E : Type*} [Monoid B] [AddCommGroup E] [Module ℂ E]
    {i : B →* FreeMonoid (K ⊕ g)} {τ : Representation ℂ B E} [τ.IsIrreducible]
    (q : IntertwiningMap ((D).comp i) τ)
    (hs : ∀ f, (∀ w, q (D w f) = 0) → f = 0)
    (C : Subrepresentation (joint ρ σ)) (hc : C ≠ ⊤)
    (x : E) : ∃ f : F, (∀ y ∈ C, f.val y = 0) ∧ q f = x := by
  let U : Subrepresentation D :=
    ⟨(C.toSubmodule.dualAnnihilator).comap (F).subtype,fun w f hf ↦
      (Submodule.mem_dualAnnihilator _).mpr
        (dual_annihilator_stable h C f ((Submodule.mem_dualAnnihilator _).mp hf) w)⟩
  let S : Subrepresentation τ :=
    ⟨U.toSubmodule.map q.toLinearMap,by
      rintro b _ ⟨v,hv,rfl⟩
      exact ⟨_,U.apply_mem_toSubmodule (i b) hv,q.isIntertwining _ _ b v⟩⟩
  rcases eq_bot_or_eq_top S with hz | ht
  · exfalso
    obtain ⟨v,hv⟩ : ∃ v, v ∉ C := by
      by_contra! hn
      exact hc (top_unique fun v _ ↦ hn v)
    obtain ⟨f,hf,hz'⟩ := exists_dual_annihilator h C hv
    have hu : f ∈ U := (Submodule.mem_dualAnnihilator _).mpr hz'
    have he : f = 0 := hs f fun w ↦ by
      have hq : q (D w f) ∈ S := ⟨_,U.apply_mem_toSubmodule w hu,rfl⟩
      rw [hz] at hq
      exact hq
    exact hf (by rw [he]; rfl)
  have hx : x ∈ S := ht.symm ▸ Submodule.mem_top
  obtain ⟨v,hv,hq⟩ := hx
  exact ⟨v,(Submodule.mem_dualAnnihilator _).mp hv,hq⟩

end Langlands.HarishChandra.Jacquet
