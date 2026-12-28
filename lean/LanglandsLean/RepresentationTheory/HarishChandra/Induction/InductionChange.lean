import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RestrictionJoint

/-! # Transport of algebraic induction -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.PairInduction

open Parabolic
attribute [local instance] additive

variable {H K l g B B' E E' : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  [Monoid B] [Monoid B'] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  (c : PairEmbedding Q P) {j : B →* FreeMonoid (K ⊕ g)} {j' : B' →* FreeMonoid (H ⊕ l)}
  {τ : Representation ℂ B E} {τ' : Representation ℂ B' E'}

set_option quotPrecheck false
local notation "Π₁" => (space P j τ).toRepresentation
local notation "Π₂" => (space Q j' τ').toRepresentation
local notation "ε₁" => (evaluation P j τ)
local notation "ε₂" => (evaluation Q j' τ')
local notation "θ" => (inclusion c.i c.b)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

/-- Restricting simultaneous actions and applying a morphism of the
inducing representations gives a unique map on inductions.

Blueprint: harish_chandra.induction_change
-/
theorem change_lift (e : B' →* B) (he : ∀ t, θ (j' t) = j (e t))
    (a : E →ₗ[ℂ] E') (ha : ∀ t x, a (τ (e t) x) = τ' t (a x)) :
    ∃! T : IntertwiningMap ((Π₁).comp θ) Π₂, ∀ w x,
      ε₂ (Π₂ w (T x)) = a (ε₁ (Π₁ (θ w) x)) := by
  let b : IntertwiningMap (((Π₁).comp θ).comp j') τ' :=
    ⟨a.comp (ε₁).toLinearMap, fun t ↦ LinearMap.ext fun x ↦ by
      change a (ε₁ (Π₁ (θ (j' t)) x)) = τ' t (a (ε₁ x))
      rw [he]
      exact (congrArg a ((ε₁).isIntertwining _ _ (e t) x)).trans (ha t _)⟩
  have h : ∀ v, Relations Q ((Π₁).comp θ) v := c.restrict_relations (induced P j τ)
  let T := lift Q j' τ' h b
  have ht (w x) : ε₂ (Π₂ w (T x)) = a (ε₁ (Π₁ (θ w) x)) := by
    rw [← T.isIntertwining]
    exact evaluation_lift Q j' τ' h b _
  refine ⟨T,ht, fun U hu ↦ DFunLike.ext _ _ fun x ↦ sub_eq_zero.mp ?_⟩
  apply eq_zero_of_evaluation Q j' τ'
  intro w
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr ((hu w x).trans (ht w x).symm)

/-- Inverse isomorphisms of the pairs and of the inducing modules
give an isomorphism on the induced modules.

Blueprint: harish_chandra.induction_change
-/
theorem change_equiv (d : PairEmbedding P Q)
    (h₁ : ∀ w, θ (inclusion d.i d.b w) = w)
    (h₂ : ∀ w, inclusion d.i d.b (θ w) = w)
    (e : B' ≃* B) (he : ∀ t, θ (j' t) = j (e t))
    (a : E ≃ₗ[ℂ] E') (ha : ∀ t x, a (τ (e t) x) = τ' t (a x)) :
    ∃ T : Representation.Equiv ((Π₁).comp θ) Π₂,
      ∀ w x, ε₂ (Π₂ w (T x)) = a (ε₁ (Π₁ (θ w) x)) := by
  obtain ⟨T,ht,_⟩ := change_lift c e.toMonoidHom he a.toLinearMap ha
  have hi (t) : inclusion d.i d.b (j t) = j' (e.symm t) := by
    have hh := he (e.symm t)
    rw [e.apply_symm_apply] at hh
    rw [← hh,h₂]
  have hi' (t y) : a.symm (τ' (e.symm t) y) = τ t (a.symm y) := by
    apply a.injective
    rw [a.apply_symm_apply, ← e.apply_symm_apply t, ha, e.symm_apply_apply, a.apply_symm_apply]
  obtain ⟨U,hu,_⟩ := change_lift d e.symm.toMonoidHom hi a.symm.toLinearMap hi'
  have hl : Function.LeftInverse U T := by
    intro x
    apply sub_eq_zero.mp
    apply eq_zero_of_evaluation P j τ
    intro w
    rw [map_sub,map_sub,hu,ht,h₁]
    exact sub_eq_zero.mpr (a.symm_apply_apply _)
  have hr : Function.RightInverse U T := by
    intro x
    apply sub_eq_zero.mp
    apply eq_zero_of_evaluation Q j' τ'
    intro w
    rw [map_sub,map_sub,ht,hu,h₂]
    exact sub_eq_zero.mpr (a.apply_symm_apply _)
  exact ⟨T.ofBijective ⟨hl.injective,hr.surjective⟩,ht⟩

end Langlands.HarishChandra.PairInduction
