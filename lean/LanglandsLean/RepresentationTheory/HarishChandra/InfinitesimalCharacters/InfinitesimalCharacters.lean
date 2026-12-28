import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping

/-! # Infinitesimal characters

The centre of the enveloping algebra acts through the specified character.
For normalized induction with right translation the opposite Harish-Chandra
projection is evaluated at ν + ρ.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A complex Lie-algebra module has infinitesimal character χ if every
central enveloping-algebra element acts as the scalar χ(z), where χ is a
complex-algebra homomorphism from the actual enveloping-algebra center.

Blueprint: unitary_shimura.infinitesimal_character
-/
def HasInfinitesimalCharacter (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ) : Prop :=
  ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) (v : V),
    (UniversalEnvelopingAlgebra.lift ℂ d) (z : UniversalEnvelopingAlgebra ℂ g) v = χ z • v

/-- The central character descends along a surjective linear map
intertwining the two actual enveloping-algebra actions.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem HasInfinitesimalCharacter.of_surjective
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} {e : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ) (F : V →ₗ[ℂ] W)
    (hF : Function.Surjective F)
    (hU : ∀ (a : UniversalEnvelopingAlgebra ℂ g) (v : V),
      F ((UniversalEnvelopingAlgebra.lift ℂ d) a v) =
        (UniversalEnvelopingAlgebra.lift ℂ e) a (F v)) :
    HasInfinitesimalCharacter e χ := by
  intro z w
  obtain ⟨v, rfl⟩ := hF w
  calc
    (UniversalEnvelopingAlgebra.lift ℂ e) (z : UniversalEnvelopingAlgebra ℂ g) (F v) =
        F ((UniversalEnvelopingAlgebra.lift ℂ d) (z : UniversalEnvelopingAlgebra ℂ g) v) :=
      (hU z v).symm
    _ = F (χ z • v) := congrArg F (hχ z v)
    _ = χ z • F v := F.map_smul (χ z) v

/-- A submodule has the same central character when its injective linear
inclusion intertwines the two actual enveloping-algebra actions.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem HasInfinitesimalCharacter.of_injective
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} {e : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter e χ) (F : V →ₗ[ℂ] W)
    (hF : Function.Injective F)
    (hU : ∀ (a : UniversalEnvelopingAlgebra ℂ g) (v : V),
      F ((UniversalEnvelopingAlgebra.lift ℂ d) a v) =
        (UniversalEnvelopingAlgebra.lift ℂ e) a (F v)) :
    HasInfinitesimalCharacter d χ := by
  intro z v
  apply hF
  calc
    F ((UniversalEnvelopingAlgebra.lift ℂ d) (z : UniversalEnvelopingAlgebra ℂ g) v) =
        (UniversalEnvelopingAlgebra.lift ℂ e) (z : UniversalEnvelopingAlgebra ℂ g) (F v) :=
      hU z v
    _ = χ z • F v := hχ z (F v)
    _ = F (χ z • v) := (F.map_smul (χ z) v).symm

end Langlands.RealCoveringGroups
