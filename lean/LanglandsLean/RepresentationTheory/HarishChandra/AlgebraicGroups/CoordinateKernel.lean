import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularOrbits
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # The kernel of evaluation and the ideal of centered coordinates -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra.Parabolic

variable {K H V E : Type*} [Group K] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {G : ComplexAffineGroup K} {i : H →* K}

variable {ι : Type*} {C : ι → K → ℂ} {L : ι → End ℂ V}
  {Q : V →ₗ[ℂ] E} (hC : ∀ X, C X 1 = 0)
  (hL : ∀ X k v, Q (ρ k (L X v)) = C X k • Q (ρ k v))

include hC hL in
/-- A polynomial in centered coordinates acts modulo their images by its constant term.

Blueprint: harish_chandra.coordinate_kernel
-/
theorem multiply_modulo (B : Submodule ℂ V) (hB : ∀ X v, L X v ∈ B)
    {a : K → ℂ} (ha : a ∈ Algebra.adjoin ℂ (Set.range C)) :
    ∀ v, ∃ w, w - a 1 • v ∈ B ∧ ∀ k, Q (ρ k w) = a k • Q (ρ k v) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨X,rfl⟩ := ha
    exact fun v ↦ ⟨L X v,by rw [hC,zero_smul,sub_zero]; exact hB X v,fun k ↦ hL X k v⟩
  | algebraMap c =>
    intro v
    refine ⟨c • v,?_,fun k ↦ ?_⟩
    · change c • v - c • v ∈ B
      rw [sub_self]
      exact B.zero_mem
    rw [map_smul,map_smul]
    rfl
  | add a b _ _ ha hb =>
    intro v
    obtain ⟨w,hw,he⟩ := ha v
    obtain ⟨u,hu,hf⟩ := hb v
    refine ⟨w+u,?_,fun k ↦ ?_⟩
    · rw [Pi.add_apply,add_smul,add_sub_add_comm]
      exact B.add_mem hw hu
    rw [map_add,map_add,he,hf,Pi.add_apply,add_smul]
  | mul a b _ _ ha hb =>
    intro v
    obtain ⟨w,hw,he⟩ := hb v
    obtain ⟨u,hu,hf⟩ := ha w
    refine ⟨u,?_,fun k ↦ ?_⟩
    · have h := B.add_mem hu (B.smul_mem (a 1) hw)
      rw [smul_sub,sub_add_sub_cancel,← mul_smul] at h
      exact h
    rw [hf,he,Pi.mul_apply,mul_smul]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every subspace containing the images of the centered coordinates
contains the entire kernel of evaluation.

Blueprint: harish_chandra.coordinate_kernel
-/
theorem coordinate_kernel (h : G.IsRational ρ) (q : IntertwiningMap (ρ.comp i) τ)
    (hs : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (hr : IsSemisimpleRepresentation (ρ.comp i)) (hq : Function.Surjective q)
    (hC : ∀ X, C X 1 = 0)
    (hL : ∀ X k v, q (ρ k (L X v)) = C X k • q (ρ k v))
    (hm : ∀ f, G.Regular f → (∀ a k, f (i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range C))
    (B : Submodule ℂ V) (hB : ∀ X v, L X v ∈ B) :
    LinearMap.ker q.toLinearMap ≤ B := by
  obtain ⟨s,hs'⟩ := exists_intertwining_lift_of_semisimple hr q hq (IntertwiningMap.id _)
  intro v hv
  change q v = 0 at hv
  let F := fun k : K ↦ ρ k⁻¹ (s (q (ρ k v)))
  have hF : F ∈ regularFunctions G V := by
    obtain ⟨U,hu,hU⟩ := h.1 v
    have horb : (fun k ↦ ρ k v) ∈ regularFunctions G V :=
      ⟨⟨U.toSubmodule,hU,fun k ↦ U.apply_mem_toSubmodule k hu⟩,h.2 v⟩
    exact regularFunctions.inverse_translate h
      (regularFunctions.postcompose horb (s.toLinearMap.comp q.toLinearMap))
  have hi (a : H) (k : K) : F (i a * k) = F k := by
    have h₁ (y) : q (ρ (i a) y) = τ a (q y) := q.isIntertwining _ _ a y
    have h₂ (y) : s (τ a y) = ρ (i a) (s y) := s.isIntertwining _ _ a y
    unfold F
    rw [mul_inv_rev,map_mul,End.mul_apply,map_mul,End.mul_apply,h₁,h₂,
      ← End.mul_apply (ρ (i a)⁻¹),← map_mul,inv_mul_cancel,map_one,End.one_apply]
  have hz : F 1 = 0 := by simp only [F,inv_one,map_one,End.one_apply,hv,map_zero]
  obtain ⟨n,w,l,he,_⟩ := finite_expansion F hF.1 0
  choose u hu hu' using fun j ↦ multiply_modulo (Q := q.toLinearMap) hC hL B hB
    (hm _ (hF.2 (l j)) (fun a k ↦ congrArg (l j) (hi a k))) (w j)
  have eq (k) : q (ρ k v) = q (ρ k (∑ j, u j)) := by
    have ht : q (ρ k (F k)) = q (ρ k v) := by
      unfold F
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
      exact hs' _
    change q.toLinearMap (ρ k v) = q.toLinearMap (ρ k (∑ j, u j))
    change q.toLinearMap (ρ k (F k)) = q.toLinearMap (ρ k v) at ht
    rw [← ht,he k]
    simp only [map_sum,map_smul,hu']
  have heq : v = ∑ j, u j := sub_eq_zero.mp
    (hs _ fun k ↦ by rw [map_sub,map_sub,eq,sub_self])
  rw [heq]
  exact B.sum_mem fun j _ ↦ by simpa only [hz,map_zero,zero_smul,sub_zero] using hu j

include hC hL in
/-- A quadratic coordinate has image in the sum of the products
of a centered coordinate with the kernel of evaluation.

Blueprint: harish_chandra.coordinate_kernel
-/
theorem quadratic_kernel (hs : ∀ v, (∀ k, Q (ρ k v) = 0) → v = 0)
    (B : Submodule ℂ V) (hB : ∀ X v, Q v = 0 → L X v ∈ B)
    (Y : ι) (ha : C Y ∈ Submodule.span ℂ
      {f | ∃ i j, ∃ b ∈ Algebra.adjoin ℂ (Set.range C), f = C i * (C j * b)}) (v : V) :
    L Y v ∈ B := by
  have hp : ∀ a ∈ Submodule.span ℂ
      {f | ∃ i j, ∃ b ∈ Algebra.adjoin ℂ (Set.range C), f = C i * (C j * b)},
      ∃ w ∈ B, ∀ k, Q (ρ k w) = a k • Q (ρ k v) := by
    intro a h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,j,b,hb,rfl⟩ := h
      obtain ⟨u,_,hu⟩ := multiply_modulo hC hL ⊤ (fun _ _ ↦ Submodule.mem_top) hb v
      have hz : Q (L j u) = 0 := by
        simpa only [map_one,End.one_apply,hC,zero_smul] using hL j 1 u
      refine ⟨_,hB i (L j u) hz,fun k ↦ ?_⟩
      rw [hL,hL,hu,Pi.mul_apply,Pi.mul_apply,mul_smul,mul_smul]
    | zero => exact ⟨0,B.zero_mem,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨w,hw,he⟩ := ha
      obtain ⟨u,hu,hf⟩ := hb
      exact ⟨_,B.add_mem hw hu,fun k ↦ by rw [map_add,map_add,he,hf,Pi.add_apply,add_smul]⟩
    | smul c a _ ha =>
      obtain ⟨w,hw,he⟩ := ha
      exact ⟨_,B.smul_mem c hw,fun k ↦ by
        rw [map_smul,map_smul,he,Pi.smul_apply,smul_eq_mul,mul_smul]⟩
  obtain ⟨w,hw,he⟩ := hp _ ha
  have hw' : L Y v = w := sub_eq_zero.mp
    (hs _ fun k ↦ by rw [map_sub,map_sub,hL,he,sub_self])
  exact hw'.symm ▸ hw

end Langlands.HarishChandra.Parabolic
