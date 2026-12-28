import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityMap

/-! Tensor–Hom adjunction and the quotient normalizer action. -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

section Adjunction

variable {k G X Y Z : Type*} [Field k] [Group G]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

local instance tensorAddCommGroup {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] : AddCommGroup (A ⊗[k] B) :=
  TensorProduct.addCommGroup

/-- The tensor–Hom adjunction intertwines the conjugation representations. -/
def representationTensorHomEquiv
    (α : Representation k G X) (β : Representation k G Y) (γ : Representation k G Z) :
    (linHom (α.tprod β) γ).Equiv (linHom α (linHom β γ)) := by
  let e : ((X ⊗[k] Y) →ₗ[k] Z) ≃ₗ[k] (X →ₗ[k] Y →ₗ[k] Z) :=
    (TensorProduct.lift.equiv (RingHom.id k) X Y Z).symm
  refine Representation.Equiv.mk e ?_
  intro g
  ext f x y
  change γ g (f (TensorProduct.map (α g⁻¹) (β g⁻¹) (x ⊗ₜ[k] y))) =
    γ g (f (α g⁻¹ x ⊗ₜ[k] β g⁻¹ y))
  rw [TensorProduct.map_tmul]

variable (H : Subgroup G) [H.Normal]

/-- An equivalence of conjugation representations identifies the actions of
the quotient on their subspaces of invariants. -/
def quotientInvariantsEquiv
    {ρ : Representation k G X} {σ : Representation k G Y} (e : ρ.Equiv σ) :
    (ρ.quotientToInvariants H).Equiv (σ.quotientToInvariants H) := by
  let F : invariants (ρ.comp H.subtype) ≃ₗ[k] invariants (σ.comp H.subtype) :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ by
        change σ h.val (e x.val) = e x.val
        exact (e.toIntertwiningMap.isIntertwining ρ σ h.val x.val).symm.trans
          (congrArg e (x.property h))⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ by
        change ρ h.val (e.symm y.val) = e.symm y.val
        exact (e.symm.toIntertwiningMap.isIntertwining σ ρ h.val y.val).symm.trans
          (congrArg e.symm (y.property h))⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.val) }
  refine Representation.Equiv.mk F ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact e.toIntertwiningMap.isIntertwining ρ σ g x.val

/-- Currying the multiplicity space preserves the Weyl action and the
orientation of the Hom space in ABPTV Definition 10.5. -/
def normalizerMultiplicityTensorHomEquiv
    (α : Representation k G X) (β : Representation k G Y) (γ : Representation k G Z) :
    (normalizerMultiplicityRepresentation H (α.tprod β) γ).Equiv
      (normalizerMultiplicityRepresentation H α (linHom β γ)) :=
  quotientInvariantsEquiv H (representationTensorHomEquiv α β γ)

/-- The dual–tensor description of linear Hom is equivariant for the
diagonal tensor action and the conjugation action, respectively. -/
def representationDualTensorEquiv (α : Representation k G X) (β : Representation k G Y)
    [FiniteDimensional k X] : (α.dual.tprod β).Equiv (linHom α β) := by
  refine Representation.Equiv.mk (dualTensorHomEquiv k X Y) ?_
  intro g
  apply TensorProduct.ext'
  intro f y
  apply LinearMap.ext
  intro x
  change dualTensorHom k X Y (α.dual g f ⊗ₜ[k] β g y) x =
    β g (dualTensorHom k X Y (f ⊗ₜ[k] y) (α g⁻¹ x))
  simp [dualTensorHom_apply, Representation.dual, map_smul]

variable {N : Type*} [Group N]
  (L : Subgroup N) [L.Normal] (p : G →* N) (hp : H.map p = L)

/-- Tensor equivalences pull back along homomorphisms with the same quotient action. -/
-- Deliberately unmarked: this is the given tensor equivalence after pullback
-- along the specified homomorphism of normalizers.
def normalizerTensorEquiv_pullback {G' W : Type*} [Group G'] [Group W]
    (H' : Subgroup G') [H'.Normal] (p : G' →* G)
    (w : G ⧸ H →* W) (w' : G' ⧸ H' →* W)
    (hw : ∀ g, w (QuotientGroup.mk (p g)) = w' (QuotientGroup.mk g))
    (α : Representation k G X) (β : Representation k W Y) (ν : Representation k G Z)
    (e : (normalizerTensorRepresentation H α (β.comp w)).Equiv ν) :
    (normalizerTensorRepresentation H' (α.comp p) (β.comp w')).Equiv (ν.comp p) :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦ by
    simpa only [normalizerTensorRepresentation, MonoidHom.comp_apply,
      Representation.tprod_apply, QuotientGroup.mk'_apply, hw] using e.isIntertwining' (p g)

end Adjunction

end Langlands.RealCoveringGroups
