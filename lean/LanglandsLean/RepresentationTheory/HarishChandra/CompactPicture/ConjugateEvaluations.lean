import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization

/-! # Conjugate-linear equivalences from compact evaluations -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Parabolic

variable {C V W E F : Type*} [Group C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

set_option maxHeartbeats 1700000 in
/-- Reconstruction of an antilinear equivalence from equality of the two
spaces of sections on the compact real group.

Blueprint: harish_chandra.conjugate_evaluations
-/
theorem conjugate_evaluations (ρ : Representation ℂ C V) (τ : Representation ℂ C W)
    (p : V →ₗ[ℂ] E) (q : W →ₗ[ℂ] F) (D : E ≃ₗ⋆[ℂ] F)
    (hp : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (hq : ∀ w, (∀ k, q (τ k w) = 0) → w = 0)
    (ha : ∀ v, ∃ w, ∀ k, q (τ k w) = D (p (ρ k v)))
    (hb : ∀ w, ∃ v, ∀ k, p (ρ k v) = D.symm (q (τ k w))) :
    ∃ S : V ≃ₗ⋆[ℂ] W, (∀ k v, S (ρ k v) = τ k (S v)) ∧
      ∀ v, q (S v) = D (p v) := by
  have he {x y} (h : ∀ k, q (τ k x) = q (τ k y)) : x = y := by
    refine sub_eq_zero.mp (hq _ fun k ↦ ?_)
    rw [map_sub,map_sub,h,sub_self]
  choose T ht using ha
  let A : V →ₗ⋆[ℂ] W :=
    { toFun := T
      map_add' := fun v u ↦ he fun k ↦ by simp only [ht,map_add]
      map_smul' := fun z v ↦ he fun k ↦ by simp only [ht,map_smul,map_smulₛₗ] }
  have hi : Function.Injective A := by
    intro v u h
    refine sub_eq_zero.mp (hp _ fun k ↦ ?_)
    rw [map_sub,map_sub,sub_eq_zero]
    apply D.injective
    rw [← ht,← ht,show T v = T u from h]
  have hs : Function.Surjective A := by
    intro w
    obtain ⟨v,hv⟩ := hb w
    refine ⟨v,he fun k ↦ ?_⟩
    change q (τ k (T v)) = _
    rw [ht,hv,D.apply_symm_apply]
  refine ⟨LinearEquiv.ofBijective A ⟨hi,hs⟩,fun k v ↦ he fun h ↦ ?_,fun v ↦ ?_⟩
  · change q (τ h (T (ρ k v))) = q (τ h (τ k (T v)))
    rw [ht,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,ht]
  change q (T v) = D (p v)
  simpa only [map_one,End.one_apply] using ht v 1

end Langlands.HarishChandra.Parabolic
