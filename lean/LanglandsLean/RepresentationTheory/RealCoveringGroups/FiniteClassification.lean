import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.FiniteDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedCentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter

/-!
# The finite case of ABPTV Proposition 2.2

A genuine character of the center of a finite double cover of an abelian group
determines exactly one irreducible complex representation up to equivalence.
Its squared dimension is the index of the center, and induction from the central
character is a direct sum of `dim π` copies of `π`.

## Knowledge base

The home node is `unitary_shimura.finite_central_character`, in the topic
`RepresentationTheory.RealCoveringGroups`. This theorem concerns finite groups;
the broader Lie-group assertion in ABPTV requires a separate argument.

## Conventions

`Rep` includes arbitrary complex representations; `FDRep` is Mathlib's category
of finite-dimensional representations. Finite dimensionality of an irreducible
representation of a finite group is proved below. The element
`⟨C.z, z_mem_center C⟩` is the distinguished kernel element regarded as an element
of the center, with no change of the underlying group element.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {G E : Type*} [CommGroup G] [Group E]

/-- A genuine character of a finite-index center determines an irreducible
representation, its dimension, and the induced decomposition. -/
theorem central_character_spec_of_finiteIndex [(Subgroup.center E).FiniteIndex]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (χ : Subgroup.center E →* ℂˣ)
    (hχz : (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1) :
    ∃ π : FDRep ℂ E,
      Representation.IsIrreducible π.ρ ∧
      C.IsGenuine π.ρ ∧
      HasCentralCharacter π.ρ χ ∧
      (∀ σ : Rep ℂ E, Representation.IsIrreducible σ.ρ →
        HasCentralCharacter σ.ρ χ → Nonempty (Representation.Equiv π.ρ σ.ρ)) ∧
      Module.finrank ℂ π ^ 2 = (Subgroup.center E).index ∧
      Nonempty (Representation.Equiv
        (Rep.ind (Subgroup.center E).subtype
          (Rep.of (centralCharacterRepresentation χ))).ρ
        (Representation.directSum (fun _ : Fin (Module.finrank ℂ π) ↦ π.ρ))) := by
  obtain ⟨π, hπ, hπχ⟩ := exists_irreducible_has_central_character χ
  let : Representation.IsIrreducible π.ρ := hπ
  have hg : C.IsGenuine π.ρ := is_genuine_of_has_central_character C hπχ hχz
  refine ⟨π, hπ, hg, hπχ, ?_, finrank_sq_eq_center_index C hg hπχ,
    nonempty_equiv_ind_central_character C π.ρ hg hπχ⟩
  intro σ hσ hσχ
  let : Representation.IsIrreducible σ.ρ := hσ
  let : FiniteDimensional ℂ σ := finiteDimensional_of_irreducible_of_central_character σ.ρ hσχ
  exact nonempty_equiv_of_genuine_central_character C hg hπχ hσχ

end Langlands.RealCoveringGroups
