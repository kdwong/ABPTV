import RealCoveringGroup.Representations.Genuine

/-!
# Central characters

A representation has central character `χ` if every central element `z` acts on
every vector by multiplication by `χ z`.

## Knowledge base

The home nodes are `unitary_shimura.central_character` and
`unitary_shimura.central_character_representation`, in the topic
`RepresentationTheory.RealCoveringGroups`.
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

/-- The distinguished kernel element of a double cover belongs to the center. -/
theorem z_mem_center {G : Type*} [Group G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : C.z ∈ Subgroup.center E :=
  Subgroup.mem_center_iff.mpr fun g ↦ (C.z_central g).symm

/-- A central character taking the value `-1` on the distinguished kernel
element makes the representation genuine, in Ma's existing sense. -/
theorem is_genuine_of_has_central_character {G : Type*} [Group G]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) {ρ : Representation ℂ E V}
    {χ : Subgroup.center E →* ℂˣ} (hχ : HasCentralCharacter ρ χ)
    (hχz : (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1) : C.IsGenuine ρ := by
  intro v
  simpa [hχz] using hχ ⟨C.z, z_mem_center C⟩ v

end Langlands.RealCoveringGroups
