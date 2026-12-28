import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple

/-! # Embeddings of multiplicity-free semisimple modules -/

namespace Langlands.RealCoveringGroups

open Representation
open scoped MonoidAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The group-algebra module of the representation on a submodule is
canonically that submodule. -/
noncomputable def subrepresentationOfSubmoduleModuleEquiv
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (P : Submodule k[G] ρ.asModule) :
    (Subrepresentation.ofSubmodule' P).toRepresentation.asModule ≃ₗ[k[G]] P := by
  let S := Subrepresentation.ofSubmodule' P
  let j : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let J := IntertwiningMap.equivLinearMapAsModule _ _ j
  have hJ : Function.Injective J := Subtype.val_injective
  have hr : LinearMap.range J = P := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofInjective J hJ).trans (LinearEquiv.ofEq _ _ hr)

/-- A nonzero finite-dimensional representation contains an irreducible
subrepresentation. -/
theorem exists_irreducible_subrepresentation_of_finite
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Nontrivial V] (ρ : Representation k G V) :
    ∃ S : Subrepresentation ρ, IsIrreducible S.toRepresentation := by
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  let : IsArtinian k[G] ρ.asModule := isArtinian_of_tower k inferInstance
  obtain ⟨P, hp⟩ := IsAtomic.exists_atom (Submodule k[G] ρ.asModule)
  let : IsSimpleModule k[G] P := isSimpleModule_iff_isAtom.mpr hp
  exact ⟨Subrepresentation.ofSubmodule' P, (irreducible_iff_isSimpleModule_asModule _).mpr
    (IsSimpleModule.congr (subrepresentationOfSubmoduleModuleEquiv ρ P))⟩

end Langlands.RealCoveringGroups
