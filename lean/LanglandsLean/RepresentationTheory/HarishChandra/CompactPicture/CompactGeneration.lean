import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularOrbits
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Generation of regular compact sections from one fiber -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Parabolic

variable {K H V E : Type*} [Group K] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {G : ComplexAffineGroup K} {i : H →* K}

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact submodule closed under multiplication by invariant functions
and surjective on one fiber contains every section.

Blueprint: harish_chandra.compact_generation
-/
theorem compact_generation (h : G.IsRational ρ) (q : IntertwiningMap (ρ.comp i) τ)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0) (W : Subrepresentation ρ)
    (hr : IsSemisimpleRepresentation (W.toRepresentation.comp i))
    (hq : ∀ x, ∃ v ∈ W, q v = x)
    (hm : ∀ f : K → ℂ, G.Regular f → (∀ a k, f (i a * k) = f k) →
      ∀ w ∈ W, ∃ u ∈ W, ∀ k, q (ρ k u) = f k • q (ρ k w)) : W = ⊤ := by
  let p : IntertwiningMap (W.toRepresentation.comp i) τ :=
    ⟨q.toLinearMap.comp W.toSubmodule.subtype,fun a ↦ LinearMap.ext fun w ↦
      q.isIntertwining _ _ a w.val⟩
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨v,hv,he⟩ := hq x
    exact ⟨⟨v,hv⟩,he⟩
  obtain ⟨s,hs'⟩ := exists_intertwining_lift_of_semisimple hr p hp (IntertwiningMap.id _)
  let D := W.toRepresentation
  have hd : G.IsRational D := by
    refine regularFunctions.rational W.toSubmodule.subtype W.toSubmodule.subtype_injective ?_
    intro w
    obtain ⟨U,hu,hU⟩ := h.1 w.val
    exact ⟨⟨U.toSubmodule,hU,fun k ↦ U.apply_mem_toSubmodule k hu⟩,h.2 w.val⟩
  refine top_unique fun v _ ↦ ?_
  let F := fun k : K ↦ D k⁻¹ (s (q (ρ k v)))
  have hF : F ∈ regularFunctions G W.toSubmodule := by
    obtain ⟨U,hu,hU⟩ := h.1 v
    have horb : (fun k ↦ ρ k v) ∈ regularFunctions G V :=
      ⟨⟨U.toSubmodule,hU,fun k ↦ U.apply_mem_toSubmodule k hu⟩,h.2 v⟩
    exact regularFunctions.inverse_translate hd
      (regularFunctions.postcompose horb (s.toLinearMap.comp q.toLinearMap))
  have hi (a : H) (k : K) : F (i a * k) = F k := by
    have h₁ (y) : q (ρ (i a) y) = τ a (q y) := q.isIntertwining _ _ a y
    have h₂ (y) : s (τ a y) = D (i a) (s y) := s.isIntertwining _ _ a y
    unfold F
    rw [mul_inv_rev,map_mul,Module.End.mul_apply,map_mul,Module.End.mul_apply,h₁,h₂,
      ← Module.End.mul_apply (D (i a)⁻¹),← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  obtain ⟨n,w,l,he,_⟩ := finite_expansion F hF.1 0
  choose u hu hu' using fun j ↦ hm _ (hF.2 (l j)) (fun a k ↦ congrArg (l j) (hi a k))
    (w j).val (w j).property
  have eq (k) : q (ρ k v) = q (ρ k (∑ j, u j)) := by
    have ht : p (D k (F k)) = q (ρ k v) := by
      unfold F
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
      exact hs' _
    rw [← ht,he k]
    simp only [map_sum,map_smul,hu']
    rfl
  have heq : v = ∑ j, u j := sub_eq_zero.mp
    (hs _ fun k ↦ by rw [map_sub,map_sub,eq,sub_self])
  exact heq.symm ▸ W.toSubmodule.sum_mem (fun j _ ↦ hu j)

end Langlands.HarishChandra.Parabolic
