import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Character

/-!
# Central characters

A representation has central character `χ` if every central element `z` acts on
every vector by multiplication by `χ z`.

## Knowledge base

The home nodes are `unitary_shimura.central_character` and
`unitary_shimura.central_character_representation`, in the topic
`RepresentationTheory.HarishChandra`.
-/

namespace Langlands.RealCoveringGroups

variable {E V : Type*} [Group E] [AddCommGroup V] [Module ℂ V]

/-- A representation has central character `χ` if each central element `z` acts
on every vector by the scalar `χ z`.

Blueprint: unitary_shimura.central_character
-/
def HasCentralCharacter (ρ : Representation ℂ E V)
    (χ : Subgroup.center E →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center E) (v : V), ρ (z : E) v = (χ z : ℂ) • v

/-- The one-dimensional representation associated to `χ` is the representation
on `ℂ` in which `z` acts by `a ↦ χ(z) * a`.

Blueprint: unitary_shimura.central_character_representation
-/
def centralCharacterRepresentation (χ : Subgroup.center E →* ℂˣ) :
    Representation ℂ (Subgroup.center E) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

@[simp]
theorem centralCharacterRepresentation_apply (χ : Subgroup.center E →* ℂˣ)
    (z : Subgroup.center E) (a : ℂ) :
    centralCharacterRepresentation χ z a = (χ z : ℂ) * a := rfl

end Langlands.RealCoveringGroups
