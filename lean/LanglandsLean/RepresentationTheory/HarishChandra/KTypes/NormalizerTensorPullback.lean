import Mathlib.RepresentationTheory.Invariants

/-! Pullback of fixed tensor spaces and their full quotient actions. -/

noncomputable section

open Module Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option Elab.async false

variable {k G N X Y Z : Type*} [CommRing k] [Group G] [Group N]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

local instance pullbackTensorAddCommGroup {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] : AddCommGroup (A ⊗[k] B) := TensorProduct.addCommGroup

/-- A homomorphism mapping one normal subgroup onto the other
identifies the corresponding fixed spaces and their quotient actions. -/
def quotientInvariantsPullbackEquiv
    (H : Subgroup G) [H.Normal] (M : Subgroup N) [M.Normal]
    (p : G →* N) (hp : H.map p = M) (ρ : Representation k N X) :
    Representation.Equiv (Representation.quotientToInvariants (ρ.comp p) H)
      ((ρ.quotientToInvariants M).comp
        (QuotientGroup.map H M p ((Subgroup.map_le_iff_le_comap).mp hp.le))) := by
  have hE : invariants ((ρ.comp p).comp H.subtype) = invariants (ρ.comp M.subtype) := by
    ext x
    change (∀ h : H, ρ (p h.val) x = x) ↔ (∀ m : M, ρ m.val x = x)
    constructor
    · intro hx m
      have hm : m.val ∈ H.map p := by
        rw [hp]
        exact m.property
      obtain ⟨h, hh, hpm⟩ := Subgroup.mem_map.mp hm
      rw [← hpm]
      exact hx ⟨h, hh⟩
    · intro hx h
      have hm : p h.val ∈ M := by
        rw [← hp]
        exact Subgroup.apply_coe_mem_map p H h
      exact hx ⟨p h.val, hm⟩
  refine Representation.Equiv.mk (LinearEquiv.ofEq _ _ hE) ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- An equivariant identification with a pulled-back representation identifies
its fixed quotient action with the pulled-back fixed quotient action. -/
def quotientInvariantsPullbackOfEquiv
    (H : Subgroup G) [H.Normal] (M : Subgroup N) [M.Normal]
    (p : G →* N) (hp : H.map p = M)
    (α : Representation k G X) (β : Representation k N Y)
    (e : Representation.Equiv α (β.comp p)) :
    Representation.Equiv (α.quotientToInvariants H)
      ((β.quotientToInvariants M).comp
        (QuotientGroup.map H M p ((Subgroup.map_le_iff_le_comap).mp hp.le))) := by
  let F : invariants (α.comp H.subtype) ≃ₗ[k] invariants ((β.comp p).comp H.subtype) :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ by
        change β (p h.val) (e x.val) = e x.val
        exact (e.toIntertwiningMap.isIntertwining α (β.comp p) h.val x.val).symm.trans
          (congrArg e (x.property h))⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ by
        change α h.val (e.symm y.val) = e.symm y.val
        exact (e.symm.toIntertwiningMap.isIntertwining (β.comp p) α h.val y.val).symm.trans
          (congrArg e.symm (y.property h))⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.val) }
  let Q : Representation.Equiv (α.quotientToInvariants H)
      (Representation.quotientToInvariants (β.comp p) H) := by
    refine Representation.Equiv.mk F ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact e.toIntertwiningMap.isIntertwining α (β.comp p) g x.val
  exact Q.trans (quotientInvariantsPullbackEquiv H M p hp β)

/-- The contragredient tensor action commutes with pullback and an
intertwining equivalence in the right factor. -/
def dualTensorPullbackRightEquiv
    (p : G →* N) (α : Representation k N X)
    (δ : Representation k G Y) (η : Representation k N Z)
    (e : Representation.Equiv δ (η.comp p)) :
    Representation.Equiv (A := k) (G := G)
      (V := Module.Dual k X ⊗[k] Y) (W := Module.Dual k X ⊗[k] Z)
      (Representation.tprod (Representation.dual (α.comp p)) δ)
      ((Representation.tprod (Representation.dual α) η).comp p) := by
  refine Representation.Equiv.mk
    (TensorProduct.congr (LinearEquiv.refl k (Module.Dual k X)) e.toLinearEquiv) ?_
  intro g
  apply TensorProduct.ext'
  intro f y
  change TensorProduct.congr (LinearEquiv.refl k (Module.Dual k X)) e.toLinearEquiv
      (TensorProduct.map ((Representation.dual (α.comp p)) g) (δ g) (f ⊗ₜ[k] y)) =
    TensorProduct.map ((Representation.dual α) (p g)) (η (p g))
      (TensorProduct.congr (LinearEquiv.refl k (Module.Dual k X)) e.toLinearEquiv
        (f ⊗ₜ[k] y))
  rw [TensorProduct.map_tmul, TensorProduct.congr_tmul,
    TensorProduct.congr_tmul, TensorProduct.map_tmul]
  have hd : (Representation.dual (α.comp p)) g f = (Representation.dual α) (p g) f := by
    apply LinearMap.ext
    intro x
    change f (α (p g⁻¹) x) = f (α ((p g)⁻¹) x)
    rw [map_inv]
  rw [hd]
  change ((Representation.dual α) (p g) f) ⊗ₜ[k] e (δ g y) =
    ((Representation.dual α) (p g) f) ⊗ₜ[k] η (p g) (e y)
  exact congrArg (fun z ↦ ((Representation.dual α) (p g) f) ⊗ₜ[k] z)
    (e.toIntertwiningMap.isIntertwining δ (η.comp p) g y)

/-- If the left action and the right summand descend to the matrix
normalizer, the corresponding fixed tensor space carries the
pullback of the quotient action there. -/
def quotientInvariantsPullbackDualTensorEquiv
    (H : Subgroup G) [H.Normal] (M : Subgroup N) [M.Normal]
    (p : G →* N) (hp : H.map p = M)
    (α : Representation k N X) (δ : Representation k G Y) (η : Representation k N Z)
    (e : Representation.Equiv δ (η.comp p)) :=
  quotientInvariantsPullbackOfEquiv (k := k) (G := G) (N := N)
    (X := Module.Dual k X ⊗[k] Y) (Y := Module.Dual k X ⊗[k] Z) H M p hp
    (Representation.tprod (Representation.dual (α.comp p)) δ)
    (Representation.tprod (Representation.dual α) η)
    (dualTensorPullbackRightEquiv p α δ η e)

end Langlands.RealCoveringGroups
