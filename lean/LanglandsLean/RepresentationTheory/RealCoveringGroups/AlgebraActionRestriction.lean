import Mathlib.Algebra.Algebra.Tower
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Intertwining

/-!
# Compact action on subquotients of a module

A group homomorphism into the multiplicative monoid of a complex algebra
acts on each module by scalar multiplication. Ordinary algebra-linear maps
are intertwiners for this action, including inclusions and quotient maps.
-/

namespace Langlands.RealCoveringGroups

variable {A K : Type*} [Ring A] [Algebra ℂ A] [Group K]
  (κ : K →* A)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]

/-- The action of a group on an algebra module through scalar multiplication.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def algebraActionRepresentation : Representation ℂ K V :=
  (Algebra.lsmul ℂ ℂ V : A →ₐ[ℂ] Module.End ℂ V).toMonoidHom.comp κ

@[simp]
theorem algebraActionRepresentation_apply (k : K) (v : V) :
    algebraActionRepresentation κ V k v = κ k • v := rfl

variable {V} {W : Type*} [AddCommGroup W] [Module ℂ W] [Module A W]
  [IsScalarTower ℂ A W]

/-- Restricting an algebra-linear map to the group action gives an intertwiner.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
def algebraActionIntertwiner (f : V →ₗ[A] W) :
    (algebraActionRepresentation κ V).IntertwiningMap (algebraActionRepresentation κ W) :=
  ⟨f.restrictScalars ℂ, fun k ↦ by ext v; exact f.map_smul (κ k) v⟩

@[simp]
theorem algebraActionIntertwiner_apply (f : V →ₗ[A] W) (v : V) :
    algebraActionIntertwiner κ f v = f v := rfl

end Langlands.RealCoveringGroups
