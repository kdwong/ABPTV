import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteClassification

/-!
# Central characters and isomorphism classes

The home assertion is `unitary_shimura.finite_central_character`, in
`RepresentationTheory.RealCoveringGroups`. Central characters give a bijection
between the isomorphism classes in a full subcategory of finite-dimensional
irreducible genuine representations and the corresponding set of characters.
The full subcategory is defined by its given property of the original `FDRep`
objects. Isomorphism classes are the quotient by Mathlib's existing categorical
isomorphism relation. They are not defined to be central characters.
-/

noncomputable section
open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

local instance fdRepModuleReal {D : Type*} [Group D] (V : FDRep ℂ D) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
local instance fdRepScalarTower {D : Type*} [Group D] (V : FDRep ℂ D) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false

/-- An isomorphism of finite-dimensional representations intertwines their actions. -/
def representationEquivOfFDRepIso {D : Type*} [Group D] {π σ : FDRep ℂ D}
    (e : π ≅ σ) : Representation.Equiv π.ρ σ.ρ := by
  let l := FDRep.isoToLinearEquiv e
  refine Representation.Equiv.mk l (fun g ↦ LinearMap.ext fun v ↦ ?_)
  rw [FDRep.Iso.conj_ρ e g]
  change l (π.ρ g v) = l (π.ρ g (l.symm (l v)))
  rw [l.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An intertwining linear equivalence gives an isomorphism of finite-dimensional representations. -/
def fdRepIsoOfRepresentationEquiv {D : Type*} [Group D] {π σ : FDRep ℂ D}
    (e : Representation.Equiv π.ρ σ.ρ) : π ≅ σ := by
  refine Action.mkIso e.toLinearEquiv.toFGModuleCatIso (fun g ↦ ?_)
  ext v
  exact e.toIntertwiningMap.isIntertwining π.ρ σ.ρ g v

variable {A D : Type*} [CommGroup A] [Group D]
  (C : RealCoveringGroup.AlgebraicDoubleCover A D)

private theorem hasCentralCharacter_of_iso {π σ : FDRep ℂ D} (e : π ≅ σ)
    {χ : Subgroup.center D →* ℂˣ} (hχ : HasCentralCharacter π.ρ χ) :
    HasCentralCharacter σ.ρ χ := by
  intro z v
  rw [FDRep.Iso.conj_ρ e (z : D)]
  let l := FDRep.isoToLinearEquiv e
  change l (π.ρ (z : D) (l.symm v)) = (χ z : ℂ) • v
  rw [hχ, l.map_smul, l.apply_symm_apply]

private theorem nonempty_iso_of_equiv {π σ : FDRep ℂ D}
    (e : Representation.Equiv π.ρ σ.ρ) : Nonempty (π ≅ σ) :=
  ⟨fdRepIsoOfRepresentationEquiv e⟩

variable [(Subgroup.center D).FiniteIndex]
  (P : ObjectProperty (FDRep ℂ D)) (S : Set (Subgroup.center D →* ℂˣ))
  (hS : ∀ χ ∈ S, (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1)
  (hP : ∀ π : FDRep ℂ D,
    P π ↔ Representation.IsIrreducible π.ρ ∧ ∃ χ : S, HasCentralCharacter π.ρ χ.1)

/-- Central characters give the bijection from isomorphism classes of the given
full subcategory to its specified set of genuine central characters.

Blueprint: unitary_shimura.finite_central_character
-/
def centralCharacterEquiv : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃ S := by
  let f : P.FullSubcategory → S := fun π ↦ ((hP π.obj).mp π.property).2.choose
  have hf (π : P.FullSubcategory) : HasCentralCharacter π.obj.ρ (f π).1 :=
    ((hP π.obj).mp π.property).2.choose_spec
  have hnontrivial (π : P.FullSubcategory) : Nontrivial π.obj := by
    let ρ : Representation ℂ D π.obj := π.obj.ρ
    have : Representation.IsIrreducible ρ := ((hP π.obj).mp π.property).1
    have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[D] ρ.asModule
    exact ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hresp {π σ : P.FullSubcategory} (e : π ≅ σ) : f π = f σ := by
    have : Nontrivial σ.obj := hnontrivial σ
    apply Subtype.ext
    have hσ : HasCentralCharacter σ.obj.ρ (f π).1 :=
      hasCentralCharacter_of_iso (P.ι.mapIso e) (hf π)
    exact hσ.eq (hf σ)
  let F : Quotient (isIsomorphicSetoid P.FullSubcategory) → S :=
    Quotient.lift f fun _ _ ⟨e⟩ ↦ hresp e
  apply Equiv.ofBijective F
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro π σ heq
    have : Representation.IsIrreducible π.obj.ρ := ((hP π.obj).mp π.property).1
    have : Representation.IsIrreducible σ.obj.ρ := ((hP σ.obj).mp σ.property).1
    have he : (f π).1 = (f σ).1 := congrArg Subtype.val heq
    have hσ : HasCentralCharacter σ.obj.ρ (f π).1 := he.symm ▸ hf σ
    obtain ⟨e⟩ := nonempty_equiv_of_genuine_central_character C
      (is_genuine_of_has_central_character C (hf π) (hS _ (f π).property)) (hf π) hσ
    obtain ⟨i⟩ := nonempty_iso_of_equiv e
    exact Quotient.sound ⟨P.isoMk i⟩
  · intro χ
    obtain ⟨π, hirr, hχ⟩ := exists_irreducible_has_central_character χ.1
    let X : P.FullSubcategory := ⟨π, (hP π).mpr ⟨hirr, χ, hχ⟩⟩
    refine ⟨Quotient.mk _ X, ?_⟩
    have : Nontrivial π := hnontrivial X
    apply Subtype.ext
    exact (hf X).eq hχ

/-- Evaluation of the class bijection gives the actual scalar action of the
center on every representative.

Blueprint: unitary_shimura.finite_central_character
-/
theorem centralCharacterEquiv_hasCentralCharacter (π : P.FullSubcategory) :
    HasCentralCharacter π.obj.ρ
      (centralCharacterEquiv C P S hS hP (Quotient.mk _ π)).1 := by
  exact ((hP π.obj).mp π.property).2.choose_spec

end Langlands.RealCoveringGroups
