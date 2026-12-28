import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightLowering
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Highest-weight vectors and their existence

Home nodes: unitary_shimura.highest_weight_vector and
unitary_shimura.highest_weight_vector_existence.
A highest-weight vector is a nonzero Cartan-weight vector killed by
the specified positive subalgebra. Generation and weight subtraction
are consequences of these conditions, not parts of the definition.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- A highest-weight vector is a nonzero weight vector annihilated by
the positive root subalgebra, relative to the specified Cartan and
positive subalgebra of the original represented Lie algebra.

Blueprint: unitary_shimura.highest_weight_vector
-/
def IsHighestWeightVector (h nPositive : LieSubalgebra ℂ L)
    (highest : Module.Dual ℂ h) (v : V) : Prop :=
  v ≠ 0 ∧ v ∈ LieModule.weightSpace V (highest : h → ℂ) ∧
    ∀ X ∈ nPositive, ⁅X, v⁆ = 0

/-- The usual highest-weight-vector conditions imply the positive-weight
subtraction property in an irreducible module with the indicated triangular sum.

Blueprint: unitary_shimura.highest_weight_vector_existence
-/
theorem IsHighestWeightVector.sub_weight_mem_closure
    [LieModule.IsIrreducible ℂ L V]
    (h nNegative nPositive b : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
    (hspan : nNegative.toSubmodule ⊔ b.toSubmodule = ⊤)
    (hb : b.toSubmodule = h.toSubmodule ⊔ nPositive.toSubmodule)
    {J : Type*} (α : J → Module.Dual ℂ h)
    (hn : nNegative.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace L (fun H : h ↦ -(α j H))).toSubmodule)
    (highest : Module.Dual ℂ h) (v : V)
    (hv : IsHighestWeightVector h nPositive highest v)
    (ξ : Module.Dual ℂ h) (hξ : LieModule.weightSpace V (ξ : h → ℂ) ≠ ⊥) :
    highest - ξ ∈ AddSubmonoid.closure (Set.range α) :=
  highestWeight_sub_weight_mem_closure_of_annihilated_positive h nNegative nPositive b
    hspan hb α hn highest v hv.1 hv.2.1 hv.2.2 ξ hξ

end Langlands.RealCoveringGroups
