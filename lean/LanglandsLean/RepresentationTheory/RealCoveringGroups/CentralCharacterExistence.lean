import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.FDRep

/-!
# Existence of irreducible representations with a prescribed central character

For every finite group, each complex character of its center is the central character
of an irreducible finite-dimensional complex representation.

## Knowledge base

The home node is `unitary_shimura.central_character_existence`, in the topic
`RepresentationTheory.RealCoveringGroups`.
-/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

variable {E : Type*} [Group E]

/-- Coinduction from a character of the center has that central character. -/
theorem has_central_character_coind (χ : Subgroup.center E →* ℂˣ) :
    HasCentralCharacter
      (Representation.coind (Subgroup.center E).subtype (centralCharacterRepresentation χ)) χ := by
  intro z f
  apply Subtype.ext
  funext x
  change f.1 (x * (z : E)) = (χ z : ℂ) • f.1 x
  rw [← (z.property.comm x).eq]
  exact (f.2 z x).trans (centralCharacterRepresentation_apply χ z (f.1 x))

set_option backward.isDefEq.respectTransparency false in
/-- Every complex character of the center of a finite group is the central character
of an irreducible finite-dimensional complex representation.

Blueprint: unitary_shimura.central_character_existence
-/
theorem exists_irreducible_has_central_character [Finite E] (χ : Subgroup.center E →* ℂˣ) :
    ∃ W : FDRep ℂ E, Representation.IsIrreducible W.ρ ∧ HasCentralCharacter W.ρ χ := by
  classical
  let χρ := centralCharacterRepresentation χ
  let A : Rep ℂ (Subgroup.center E) := Rep.of χρ
  let V := Representation.coindV (Subgroup.center E).subtype χρ
  let ρ : Representation ℂ E V := Representation.coind (Subgroup.center E).subtype χρ
  have hcentral : HasCentralCharacter ρ χ := has_central_character_coind χ
  let f : V := ⟨Rep.indToCoindAux A 1 1, fun z x ↦
    Rep.indToCoindAux_mul_snd 1 x 1 z⟩
  have hf : f ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : V ↦ v.1 1) h
    simp [f] at h1
  have : Nontrivial V := ⟨⟨f, 0, hf⟩⟩
  let : AddCommGroup ρ.asModule := inferInstanceAs (AddCommGroup V)
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.nontrivial
  obtain ⟨N, hN⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[E] ρ.asModule
  let σ := Representation.ofModule (k := ℂ) (G := E) N
  have hσ : Representation.IsIrreducible σ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule N).mp hN
  have hσχ : HasCentralCharacter σ χ := by
    intro z v
    apply Subtype.ext
    change (MonoidAlgebra.single (z : E) 1 • v.1 : ρ.asModule) =
      algebraMap ℂ ℂ[E] (χ z : ℂ) • v.1
    rw [Representation.single_smul, one_smul, IsScalarTower.algebraMap_smul]
    change ρ (z : E) v.1 = (χ z : ℂ) • v.1
    exact hcentral z v.1
  let eN : RestrictScalars ℂ ℂ[E] N ≃ₗ[ℂ] N :=
    { toAddEquiv := RestrictScalars.addEquiv ℂ ℂ[E] N
      map_smul' := fun r x ↦ by
        change algebraMap ℂ ℂ[E] r • (RestrictScalars.addEquiv ℂ ℂ[E] N x) =
          r • RestrictScalars.addEquiv ℂ ℂ[E] N x
        exact IsScalarTower.algebraMap_smul ℂ[E] r _ }
  have : Module.Finite ℂ N :=
    FiniteDimensional.of_injective (N.subtype.restrictScalars ℂ) Subtype.val_injective
  have : Module.Finite ℂ (RestrictScalars ℂ ℂ[E] N) := Module.Finite.equiv eN.symm
  let e := (Module.finBasis ℂ (RestrictScalars ℂ ℂ[E] N)).equivFun
  let τ : Representation ℂ E (Fin (Module.finrank ℂ (RestrictScalars ℂ ℂ[E] N)) → ℂ) :=
    e.conjRingEquiv.toMonoidHom.comp σ
  let f : σ.IntertwiningMap τ := ⟨e.toLinearMap, fun g ↦ by ext v; simp [τ]⟩
  let fR := Representation.IntertwiningMap.equivLinearMapAsModule σ τ f
  have hfR : Function.Bijective fR := e.bijective
  have hτ : Representation.IsIrreducible τ := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    exact (LinearMap.isSimpleModule_iff_of_bijective fR hfR).mp
      ((Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ)
  refine ⟨FDRep.of τ, hτ, ?_⟩
  intro z v
  change e (σ (z : E) (e.symm v)) = (χ z : ℂ) • v
  rw [hσχ z, e.map_smul, e.apply_symm_apply]

end Langlands.RealCoveringGroups
