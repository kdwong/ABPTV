import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerTensorHom

/-! The quotient action on a tensor Hom with a decomposed right factor. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Module Representation
open scoped DirectSum TensorProduct
attribute [local instance] tensorAddCommGroup
set_option backward.isDefEq.respectTransparency false

section Congruence

variable {k G J : Type*} [Field k] [Group G] [DecidableEq J]
  {V W : J → Type*} [(j : J) → AddCommGroup (V j)] [(j : J) → Module k (V j)]
  [(j : J) → AddCommGroup (W j)] [(j : J) → Module k (W j)]

/-- Equivalences of summands induce an equivalence of direct sum actions. -/
def representationDirectSumCongrEquiv
    {ρ : ∀ j, Representation k G (V j)} {σ : ∀ j, Representation k G (W j)}
    (e : ∀ j, (ρ j).Equiv (σ j)) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) := by
  refine Representation.Equiv.mk
    (DirectSum.congrLinearEquiv (fun j ↦ (e j).toLinearEquiv)) ?_
  intro g
  apply LinearMap.ext
  intro x
  apply DFinsupp.ext
  intro j
  change e j (ρ j g (x j)) = σ j g (e j (x j))
  exact (e j).toIntertwiningMap.isIntertwining (ρ j) (σ j) g (x j)

end Congruence

section Multiplicity

variable {k G X Y Z J : Type*} [Field k] [Group G] [Fintype J] [DecidableEq J]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
  {V : J → Type*} [(j : J) → AddCommGroup (V j)] [(j : J) → Module k (V j)]
  (H : Subgroup G) [H.Normal]

/-- Projection to each target summand decomposes the full Cartan Hom
and intertwines the normalizer quotient actions. -/
def normalizerMultiplicityDirectSumEquiv
    (α : Representation k G X) (δ : ∀ j, Representation k G (V j)) :
    (normalizerMultiplicityRepresentation H α (Representation.directSum δ)).Equiv
      (Representation.directSum (fun j ↦ normalizerMultiplicityRepresentation H α (δ j))) := by
  let U (j : J) := ↥(NormalizerMultiplicity H α (δ j))
  let E := DirectSum.linearEquivFunOnFintype k J V
  let F := DirectSum.linearEquivFunOnFintype k J U
  have ev (v : ∀ j, V j) (j : J) : E.symm v j = v j :=
    congrFun (E.apply_symm_apply v) j
  let A : NormalizerMultiplicity H α (Representation.directSum δ) ≃ₗ[k] (∀ j, U j) :=
    { toFun := fun f j ↦ ⟨
        { toFun := fun x ↦ f.val x j
          map_add' := by intros; rw [map_add]; rfl
          map_smul' := by intros; rw [map_smul]; rfl }, fun h ↦ by
        apply LinearMap.ext
        intro x
        exact congrArg (fun y : ⨁ j, V j ↦ y j) (LinearMap.congr_fun (f.property h) x)⟩
      invFun := fun v ↦ ⟨E.symm.toLinearMap.comp (LinearMap.pi (fun j ↦ (v j).val)), fun h ↦ by
        apply LinearMap.ext
        intro x
        apply DFinsupp.ext
        intro j
        change δ j h.val (E.symm (fun j ↦ (v j).val (α h.val⁻¹ x)) j) =
          E.symm (fun j ↦ (v j).val x) j
        rw [ev, ev]
        exact LinearMap.congr_fun ((v j).property h) x⟩
      left_inv := fun f ↦ Subtype.ext (LinearMap.ext fun x ↦ E.symm_apply_apply (f.val x))
      right_inv := fun v ↦ funext fun j ↦ Subtype.ext (LinearMap.ext fun x ↦
        ev (fun i ↦ (v i).val x) j)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  refine Representation.Equiv.mk (A.trans F.symm) ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  apply LinearMap.ext
  intro x
  apply F.injective
  funext j
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change (F (F.symm (A ((normalizerMultiplicityRepresentation H α
      (Representation.directSum δ)) (QuotientGroup.mk g) x))) j).val v =
    (F ((Representation.directSum (fun j ↦ normalizerMultiplicityRepresentation H α (δ j)))
      (QuotientGroup.mk g) (F.symm (A x))) j).val v
  rw [F.apply_symm_apply]
  change δ j g (x.val (α g⁻¹ v) j) =
    δ j g ((F (F.symm (A x)) j).val (α g⁻¹ v))
  rw [F.apply_symm_apply]
  rfl

/-- A decomposition of the right spin Hom gives a decomposition of
the full contravariant multiplicity into fixed dual tensor summands. -/
def normalizerMultiplicityHomDirectSumTensorEquiv [FiniteDimensional k X]
    (α : Representation k G X) (β : Representation k G Y) (γ : Representation k G Z)
    (δ : ∀ j, Representation k G (V j))
    (e : (linHom β γ).Equiv (Representation.directSum δ)) :
    (normalizerMultiplicityRepresentation H (α.tprod β) γ).Equiv
      (Representation.directSum (fun j : J ↦
        Representation.quotientToInvariants (k := k) (V := Module.Dual k X ⊗[k] V j)
          (α.dual.tprod (δ j)) H)) :=
  (normalizerMultiplicityTensorHomEquiv H α β γ).trans
    ((normalizerMultiplicityEquiv H α e).trans
      ((normalizerMultiplicityDirectSumEquiv H α δ).trans
        (representationDirectSumCongrEquiv (fun j ↦
          quotientInvariantsEquiv H (representationDualTensorEquiv α (δ j)).symm))))

end Multiplicity
end

open Module Representation
open scoped DirectSum TensorProduct
attribute [local instance] tensorAddCommGroup
variable {k G : Type*} [Field k] [Group G]
  {X Y Z W : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
  {J : Type*} [DecidableEq J] {V : J → Type*}
  [(j : J) → AddCommGroup (V j)] [(j : J) → Module k (V j)]

local instance directSumTensorAddCommGroup :
    AddCommGroup (⨁ j : J, Module.Dual k X ⊗[k] V j) :=
  Module.addCommMonoidToAddCommGroup k

local instance tensorDirectSumAddCommGroup :
    AddCommGroup (Module.Dual k X ⊗[k] (⨁ j : J, V j)) :=
  TensorProduct.addCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- Given an equivariant decomposition of the right Hom, the full
contravariant normalizer multiplicity decomposes into the quotient
actions on the invariants of the corresponding tensor summands. -/
def normalizerMultiplicityDecomposeRightHom [Fintype J] [FiniteDimensional k X]
    (H : Subgroup G) [H.Normal]
    (α : Representation k G X) (β : Representation k G Y) (γ : Representation k G Z)
    (δ : ∀ j, Representation k G (V j))
    (e : Representation.Equiv (linHom β γ) (Representation.directSum δ)) :
    (normalizerMultiplicityRepresentation H (α.tprod β) γ).Equiv
      (Representation.directSum (fun j : J ↦
        Representation.quotientToInvariants (k := k) (V := Module.Dual k X ⊗[k] V j)
          (α.dual.tprod (δ j)) H)) :=
  normalizerMultiplicityHomDirectSumTensorEquiv H α β γ δ e

end Langlands.RealCoveringGroups
