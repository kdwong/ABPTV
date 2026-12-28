import Mathlib.Algebra.Algebra.Tower
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Compact action on subquotients of a module

A group homomorphism into the multiplicative monoid of a complex algebra
acts on each module by scalar multiplication. Ordinary algebra-linear maps
are intertwiners for this action, including inclusions and quotient maps.
-/

namespace Langlands.RealCoveringGroups

/-- Every vector belongs to a finite-dimensional invariant complex subspace.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def IsLocallyFinite {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) : Prop :=
  ∀ v : V, ∃ S : Subrepresentation ρ,
    v ∈ S ∧ Module.Finite ℂ S.toSubmodule

variable {A K : Type*} [Ring A] [Algebra ℂ A] [Group K]
  (κ : K →* A)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]

/-- The action of a group on an algebra module through scalar multiplication.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def algebraActionRepresentation : Representation ℂ K V :=
  (Algebra.lsmul ℂ ℂ V : A →ₐ[ℂ] Module.End ℂ V).toMonoidHom.comp κ

variable {V} {W : Type*} [AddCommGroup W] [Module ℂ W] [Module A W]
  [IsScalarTower ℂ A W]

/-- Restricting an algebra-linear map to the group action gives an intertwiner.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def algebraActionIntertwiner (f : V →ₗ[A] W) :
    (algebraActionRepresentation κ V).IntertwiningMap (algebraActionRepresentation κ W) :=
  ⟨f.restrictScalars ℂ, fun k ↦ by ext v; exact f.map_smul (κ k) v⟩

end Langlands.RealCoveringGroups
