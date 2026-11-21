import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityHomDirectSum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityDirectSum
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-! The quotient action on a tensor Hom with a decomposed right factor. -/

noncomputable section

open Module Representation
open scoped DirectSum TensorProduct

namespace Langlands.RealCoveringGroups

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

/-- The diagonal tensor action respects an equivalence in the second factor. -/
def representationTensorRightCongr (α : Representation k G X)
    {β : Representation k G Y} {γ : Representation k G Z} (e : β.Equiv γ) :
    Representation.Equiv (α.tprod β) (α.tprod γ) := by
  refine Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl k X) e.toLinearEquiv) ?_
  intro g
  apply TensorProduct.ext'
  intro x y
  change TensorProduct.congr (LinearEquiv.refl k X) e.toLinearEquiv
        (TensorProduct.map (α g) (β g) (x ⊗ₜ[k] y)) =
    TensorProduct.map (α g) (γ g)
        (TensorProduct.congr (LinearEquiv.refl k X) e.toLinearEquiv (x ⊗ₜ[k] y))
  rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
    TensorProduct.map_tmul]
  exact congrArg (fun z ↦ α g x ⊗ₜ[k] z)
    (e.toIntertwiningMap.isIntertwining β γ g y)

set_option backward.isDefEq.respectTransparency false in
/-- The distributivity of tensor products over direct sums is equivariant
for the diagonal action. -/
def representationTensorDirectSumRightEquiv
    (α : Representation k G X) (δ : ∀ j, Representation k G (V j)) :
    Representation.Equiv (α.tprod (Representation.directSum δ))
      (Representation.directSum (fun j ↦ α.tprod (δ j))) := by
  refine Representation.Equiv.mk (TensorProduct.directSumRight k k X V) ?_
  intro g
  apply TensorProduct.ext'
  intro x y
  apply DFinsupp.ext
  intro j
  change ((TensorProduct.directSumRight k k X V)
      (TensorProduct.map (α g) (Representation.directSum δ g) (x ⊗ₜ[k] y))) j =
    TensorProduct.map (α g) (δ j g) ((TensorProduct.directSumRight k k X V) (x ⊗ₜ[k] y) j)
  rw [TensorProduct.map_tmul, TensorProduct.directSumRight_tmul,
    TensorProduct.directSumRight_tmul, TensorProduct.map_tmul]
  rfl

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
