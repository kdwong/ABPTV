import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions

/-!
# Unitarizability of the chosen distinguished ordinary quotient

Home entry: `unitary_shimura.real_classical_injection`.
The existing distinguished constituent is represented by its existing
ordinary quotient. The theorem identifies its unitarizability with that
used in the existing complementary-series definition.

## Conversion glossary

Real scalar multiplication on the chosen complex ordinary quotient is
the restriction of its complex scalar multiplication.
-/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance chosenUnitarityRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance chosenUnitarityScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
/-- Unitarizability of the distinguished constituent is unitarizability of
the existing chosen ordinary quotient, with its inherited actions. -/
theorem isUnitarizableDistinguishedConstituent_iff_chosen
    {K L U V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (μ : Representation ℂ K U) (π : Representation ℂ K V)
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hJ : HasDistinguishedJointTypeSubquotient μ π d) :
    IsUnitarizableDistinguishedConstituent π d μ ↔
      IsUnitarizable (distinguishedJointRepresentation hJ).compactAction
        (realLieAction (distinguishedJointRepresentation hJ).lieAction) := by
  let κ := jointActionCompactHom π d
  have hm := hJ.constituent_multiplicity
  have hp : 0 < Module.finrank ℂ
      (μ.IntertwiningMap (algebraActionRepresentation κ hJ.constituent)) := by
    rw [hm]
    exact Nat.zero_lt_one
  let : Module.Finite ℂ (μ.IntertwiningMap
      (algebraActionRepresentation κ hJ.constituent)) := Module.finite_of_finrank_pos hp
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact isUnitarizableDistinguishedConstituent_iff π d μ hJ hJ.numerator
    hJ.denominator hJ.constituent_isSimple f hf

end Langlands.RealCoveringGroups
