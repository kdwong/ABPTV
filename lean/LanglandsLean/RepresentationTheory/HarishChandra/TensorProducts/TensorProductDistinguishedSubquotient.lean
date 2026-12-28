import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductIrreducibility
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointSubquotientRecognition

/-! # Recognition of a simple subquotient containing a given type -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C g E F J : Type*} [Group C] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup J] [Module ℂ J]
  (ρ : Representation ℂ C E) (d : g →ₗ⁅ℂ⁆ Module.End ℂ E)

local notation "A" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

attribute [local instance] jointActionSubmoduleAddCommGroup

/-- The given pair of actions is isomorphic to a simple subquotient of
the ambient pair of actions and contains the specified compact type.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def IsSimpleJointTypeSubquotient (μ : Representation ℂ C J) (π : Representation ℂ C F)
    (s : g →ₗ⁅ℂ⁆ Module.End ℂ F) : Prop :=
  ∃ (P : Submodule A E) (N : Submodule A P)
    (e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N)) π),
    IsSimpleModule A (P ⧸ N) ∧
    (∀ X v, e (jointActionModuleLieHom ρ d (P ⧸ N) X v) = s X (e v)) ∧
    ∃ i : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)), i ≠ 0

end Langlands.RealCoveringGroups
