import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient

/-! # Transport of Hermitian duality -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : C →* K} {U : Set g} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type*} [AddCommGroup F] [Module ℂ F] {P : HarishChandraPair K g}
  {π : Representation ℂ K F} {γ : g →ₗ⁅ℂ⁆ End ℂ F}

/-- Composition with an isomorphism onto the contragredient gives a Hermitian duality.

Blueprint: harish_chandra.hermitian_transport
-/
theorem IsHermitianDuality.of_equiv (h : IsGKModule P ρ σ)
    (S : W ≃ₗ⋆[ℂ] F) (hc : ∀ k w, S (τ (r k) w) = π (r k) (S w))
    (hl : ∀ X ∈ U, ∀ w, S (d X w) = γ X (S w))
    (a : Representation.Equiv (joint π γ) (joint (dual ρ) (dualLie h))) :
    IsHermitianDuality r U ρ σ τ d (S.trans a.toLinearEquiv) := by
  constructor
  · intro k w v
    have he : a (π (r k) (S w)) = dual ρ (r k) (a (S w)) :=
      a.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inl (r k))) _
    change (a (S (τ (r k) w))).val _ = (a (S w)).val v
    rw [hc,he]
    change (a (S w)).val (ρ (r k)⁻¹ (ρ (r k) v)) = _
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  intro X hX w v
  have he : a (γ X (S w)) = dualLie h X (a (S w)) :=
    a.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr X)) _
  change (a (S (d X w))).val v + (a (S w)).val _ = 0
  rw [hl X hX,he]
  exact neg_add_cancel _

/-- A change of realization of the second module preserves Hermitian duality.

Blueprint: harish_chandra.hermitian_transport
-/
theorem IsHermitianDuality.transport (h : IsHermitianDuality r U ρ σ τ d D)
    (a : Representation.Equiv (joint π γ) (joint τ d)) :
    IsHermitianDuality r U ρ σ π γ (a.toLinearEquiv.trans D) := by
  constructor
  · intro k w v
    have he : a (π (r k) w) = τ (r k) (a w) :=
      a.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inl (r k))) _
    change (D (a (π (r k) w))).val _ = (D (a w)).val v
    rw [he,h.compact]
  intro X hX w v
  have he : a (γ X w) = d X (a w) := Hom.lie a.toIntertwiningMap X w
  change (D (a (γ X w))).val v + (D (a w)).val _ = 0
  rw [he,h.lie X hX]

end Langlands.HarishChandra
