import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ComplexScalarRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointRepresentationClasses
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantFormEquivalence

/-! # Unitarity of joint isomorphism classes

The complex Lie algebra is the complexification of the given real form.
An invariant positive definite Hermitian form is transported along joint
isomorphisms, so unitarity is well defined on the quotient.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] complexModuleReal complexModuleScalarTower

namespace JointRepresentation

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]

/-- A joint representation of a compact group and a complexified real Lie
algebra is unitarizable when its compact and underlying real Lie actions
admit the invariant positive definite form of `IsUnitarizable`.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.theta_unitarity_equivalence
-/
def IsUnitarizable (X : JointRepresentation.{0} K (ℂ ⊗[ℝ] L)) : Prop :=
  RealCoveringGroups.IsUnitarizable X.compactAction (realLieAction X.lieAction)

theorem IsIsomorphic.isUnitarizable_iff
    {X Y : JointRepresentation.{0} K (ℂ ⊗[ℝ] L)} (h : X.IsIsomorphic Y) :
    X.IsUnitarizable ↔ Y.IsUnitarizable := by
  obtain ⟨e, hK, hL⟩ := h
  let f : Representation.Equiv X.compactAction Y.compactAction :=
    Representation.Equiv.mk e (fun k ↦ LinearMap.ext (hK k))
  exact isUnitarizable_iff_of_intertwining_equiv f (fun Z v ↦ hL (1 ⊗ₜ[ℝ] Z) v)

/-- An isomorphism class is unitarizable if one, equivalently every,
representative admits an invariant positive definite Hermitian form.

Blueprint: harish_chandra.joint_unitarity, unitary_shimura.theta_unitarity_equivalence
-/
def IsUnitarizableClass :
    IsomorphismClasses (fun _ : JointRepresentation.{0} K (ℂ ⊗[ℝ] L) ↦ True) → Prop :=
  Quotient.lift (fun X ↦ X.val.IsUnitarizable)
    (fun _ _ h ↦ propext h.isUnitarizable_iff)

end JointRepresentation

end Langlands.RealCoveringGroups
