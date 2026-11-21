import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module

/-! # Embeddings of multiplicity-free semisimple modules -/

namespace Langlands.RealCoveringGroups

/-- A semisimple module with pairwise nonisomorphic simple summands embeds
whenever each of its simple summands embeds.

Blueprint: unitary_shimura.multiplicity_free_embedding
-/
theorem exists_injective_linearMap_of_multiplicityFree
    {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsSemisimpleModule R M]
    (hdistinct : ∀ (P Q : Submodule R M), IsSimpleModule R P → IsSimpleModule R Q →
      Nonempty (P ≃ₗ[R] Q) → P = Q)
    (hoccurs : ∀ P : Submodule R M, IsSimpleModule R P →
      ∃ f : P →ₗ[R] N, Function.Injective f) :
    ∃ f : M →ₗ[R] N, Function.Injective f := by
  classical
  obtain ⟨s, e, _, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
  choose a ha using fun i : s ↦ hoccurs i.1 (hs i)
  let F := (DFinsupp.lsum ℕ a).comp e.toLinearMap
  refine ⟨F, LinearMap.ker_eq_bot.mp ?_⟩
  by_contra hker
  obtain ⟨P, hP, hPK⟩ := (eq_bot_or_exists_atom_le (LinearMap.ker F)).resolve_left hker
  let : IsSimpleModule R P := isSimpleModule_iff_isAtom.mpr hP
  let : Nontrivial P := IsSimpleModule.nontrivial R P
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  let c (i : s) : P →ₗ[R] i.1 := (DFinsupp.lapply i).comp (e.toLinearMap.comp P.subtype)
  have hxe : e (x : M) ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    exact e.injective (h.trans (map_zero e).symm)
  obtain ⟨i, hi⟩ : ∃ i, e (x : M) i ≠ 0 := by
    by_contra! h
    exact hxe (DFinsupp.ext h)
  have hci : c i ≠ 0 := fun h ↦ hi (DFunLike.congr_fun h x)
  let : IsSimpleModule R i.1 := hs i
  let ci := LinearEquiv.ofBijective (c i) (LinearMap.bijective_of_ne_zero hci)
  have hco (j : s) (hj : j ≠ i) : e (x : M) j = 0 := by
    by_contra hval
    have hcj : c j ≠ 0 := fun h ↦ hval (DFunLike.congr_fun h x)
    let : IsSimpleModule R j.1 := hs j
    let cj := LinearEquiv.ofBijective (c j) (LinearMap.bijective_of_ne_zero hcj)
    exact hj (Subtype.ext (hdistinct _ _ (hs j) (hs i) ⟨cj.symm.trans ci⟩))
  have he : e (x : M) = DFinsupp.single i (e (x : M) i) := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne hj, hco j hj]
  have hz : DFinsupp.lsum ℕ a (e (x : M)) = 0 := hPK x.property
  rw [he, DFinsupp.lsum_single] at hz
  exact hi (ha i (hz.trans (map_zero (a i)).symm))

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

set_option backward.isDefEq.respectTransparency false in
/-- A multiplicity-free semisimple representation embeds equivariantly
when each irreducible subrepresentation embeds equivariantly.

Blueprint: unitary_shimura.multiplicity_free_embedding
-/
theorem exists_injective_intertwiningMap_of_multiplicityFree
    {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (hρ : IsSemisimpleRepresentation ρ)
    (hdistinct : ∀ S T : Subrepresentation ρ,
      IsIrreducible S.toRepresentation → IsIrreducible T.toRepresentation →
      Nonempty (Equiv S.toRepresentation T.toRepresentation) → S = T)
    (hoccurs : ∀ S : Subrepresentation ρ, IsIrreducible S.toRepresentation →
      ∃ f : S.toRepresentation.IntertwiningMap σ, Function.Injective f) :
    ∃ f : ρ.IntertwiningMap σ, Function.Injective f := by
  let : IsSemisimpleModule k[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let S (P : Submodule k[G] ρ.asModule) := Subrepresentation.ofSubmodule' P
  let e (P : Submodule k[G] ρ.asModule) := subrepresentationOfSubmoduleModuleEquiv ρ P
  have hsimple (P : Submodule k[G] ρ.asModule) (hP : IsSimpleModule k[G] P) :
      IsIrreducible (S P).toRepresentation := by
    let := hP
    exact (irreducible_iff_isSimpleModule_asModule _).mpr (IsSimpleModule.congr (e P))
  have hPQ (P Q : Submodule k[G] ρ.asModule) (hP : IsSimpleModule k[G] P)
      (hQ : IsSimpleModule k[G] Q) (h : Nonempty (P ≃ₗ[k[G]] Q)) : P = Q := by
    obtain ⟨u⟩ := h
    let E := (e P).trans (u.trans (e Q).symm)
    let f := (IntertwiningMap.equivLinearMapAsModule (S P).toRepresentation (S Q).toRepresentation).symm
      E.toLinearMap
    let g := f.ofBijective E.bijective
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm.injective
      (hdistinct (S P) (S Q) (hsimple P hP) (hsimple Q hQ) ⟨g⟩)
  have hN (P : Submodule k[G] ρ.asModule) (hP : IsSimpleModule k[G] P) :
      ∃ f : P →ₗ[k[G]] σ.asModule, Function.Injective f := by
    obtain ⟨j, hj⟩ := hoccurs (S P) (hsimple P hP)
    let J := IntertwiningMap.equivLinearMapAsModule _ _ j
    exact ⟨J.comp (e P).symm.toLinearMap, hj.comp (e P).symm.injective⟩
  obtain ⟨F, hF⟩ := exists_injective_linearMap_of_multiplicityFree hPQ hN
  exact ⟨(IntertwiningMap.equivLinearMapAsModule ρ σ).symm F, hF⟩

end Langlands.RealCoveringGroups
