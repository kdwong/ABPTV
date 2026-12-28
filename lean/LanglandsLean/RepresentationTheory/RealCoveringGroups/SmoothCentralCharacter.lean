import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.OpenCentre
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses

/-! # Smooth genuine representations of abelian covering groups -/

open CategoryTheory
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace

variable {W H E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [Group E] [TopologicalSpace E] [ChartedSpace H E] [LieGroup I ∞ E]

omit [LieGroup I ∞ E] in
private theorem existsUnique_smooth_genuine_central_character_of_finite
    {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [Fact (IsOpen (Subgroup.center E : Set E))]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ E V) [ρ.IsIrreducible] (hg : C.IsGenuine ρ)
    (hs : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ∃! χ : Subgroup.center E →* ℂˣ,
      HasCentralCharacter ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)) := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨χ, hχ⟩ := exists_has_central_character_of_irreducible ρ
  have hz : (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply smul_left_injective ℂ hv
    exact (hχ ⟨C.z, z_mem_center C⟩ v).symm.trans (by
      simpa only [neg_smul, one_smul] using hg v)
  exact ⟨χ, ⟨hχ, hz, hχ.contMDiff_of_isSmoothFiniteRepresentation hV hs⟩,
    fun ψ hψ ↦ hψ.1.eq hχ⟩

set_option backward.isDefEq.respectTransparency false in
/-- For an abelian Lie group with finite component group, a genuine smooth
central character determines a smooth irreducible representation of its double
cover. The squared dimension is the index of the centre. The smooth induced
representation is the sum of as many copies as that dimension. Conversely,
every smooth finite-dimensional genuine irreducible has a unique smooth
genuine central character.

Blueprint: unitary_shimura.abelian_covering_central_character
-/
theorem smooth_abelian_covering_central_character_spec
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    letI : Fact (IsOpen (Subgroup.center E : Set E)) :=
      ⟨isOpen_center_of_abelian_coveringMap C hp⟩
    (∀ σ : FDRep ℂ E,
      letI : Module ℝ σ := Module.restrictScalars ℝ ℂ σ
      letI : IsScalarTower ℝ ℂ σ := IsScalarTower.restrictScalars ℝ ℂ σ
      Representation.IsIrreducible σ.ρ → C.IsGenuine σ.ρ →
      IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ σ) σ.ρ →
      ∃! χ : Subgroup.center E →* ℂˣ,
        HasCentralCharacter σ.ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
        ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))) ∧
    ∀ (χ : Subgroup.center E →* ℂˣ), (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)) →
      ∃ π : FDRep ℂ E,
        letI : Module ℝ π := Module.restrictScalars ℝ ℂ π
        letI : IsScalarTower ℝ ℂ π := IsScalarTower.restrictScalars ℝ ℂ π
        Representation.IsIrreducible π.ρ ∧ C.IsGenuine π.ρ ∧ HasCentralCharacter π.ρ χ ∧
        IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ π) π.ρ ∧
        (∀ σ : Rep ℂ E, Representation.IsIrreducible σ.ρ →
          HasCentralCharacter σ.ρ χ → Nonempty (Representation.Equiv π.ρ σ.ρ)) ∧
        Module.finrank ℂ π ^ 2 = (Subgroup.center E).index ∧
        Nonempty (Representation.Equiv
          (smoothFiniteCoinducedSubrepresentation I (MonoidHom.id E) (Subgroup.center E).subtype
            (centralCharacterRepresentation χ)).toRepresentation
          (Representation.directSum (fun _ : Fin (Module.finrank ℂ π) ↦ π.ρ))) := by
  classical
  let : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
  have : (Subgroup.center E).FiniteIndex := finiteIndex_center_of_abelian_coveringMap C hp
  constructor
  · intro σ
    let : Module ℝ σ := Module.restrictScalars ℝ ℂ σ
    let : IsScalarTower ℝ ℂ σ := IsScalarTower.restrictScalars ℝ ℂ σ
    intro hσ hg hs
    let : Representation.IsIrreducible σ.ρ := hσ
    exact existsUnique_smooth_genuine_central_character_of_finite C _ σ.ρ hg hs
  · intro χ hz hχs
    obtain ⟨π, hπ, hg, hχ, hu, hd, ⟨hInd⟩⟩ := central_character_spec_of_finiteIndex C χ hz
    let : Module ℝ π := Module.restrictScalars ℝ ℂ π
    let : IsScalarTower ℝ ℂ π := IsScalarTower.restrictScalars ℝ ℂ π
    have hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ π) π.ρ :=
      hχ.isSmoothFiniteRepresentation _ hχs
    refine ⟨π, hπ, hg, hχ, hs, hu, hd, ?_⟩
    let A := Rep.of (centralCharacterRepresentation χ)
    let τ := Representation.coind (Subgroup.center E).subtype (centralCharacterRepresentation χ)
    let T := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id E) (Subgroup.center E).subtype
      (centralCharacterRepresentation χ)
    have hT : T = ⊤ := smoothFiniteCoinducedSubrepresentation_eq_top_of_central_character
      (MonoidHom.id E) χ hχs
    let j : T.toRepresentation.IntertwiningMap τ :=
      ⟨T.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
    have hj : Function.Bijective j := ⟨Subtype.val_injective, fun f ↦
      ⟨⟨f, by change f ∈ T; rw [hT]; trivial⟩, rfl⟩⟩
    exact ⟨(j.ofBijective hj).trans ((Representation.equivOfIso (Rep.indCoindIso A)).symm.trans hInd)⟩

omit [LieGroup I ∞ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse classification applies to every irreducible genuine smooth
locally finite representation. Its finite dimension follows from irreducibility.

Blueprint: unitary_shimura.abelian_covering_central_character
-/
theorem existsUnique_smooth_genuine_central_character
    {G V : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    [AddCommGroup V] [Module ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G))
    (ρ : Representation ℂ E V) [ρ.IsIrreducible] (hg : C.IsGenuine ρ)
    (hs : letI : Module ℝ V := Module.restrictScalars ℝ ℂ V
          letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
          IsSmoothLocallyFinite (I := I) ρ) :
    letI : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
    Module.Finite ℂ V ∧ ∃! χ : Subgroup.center E →* ℂˣ,
      HasCentralCharacter ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)) := by
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
  obtain ⟨hV, hsV⟩ := hs.finite_smooth_of_irreducible
  exact ⟨hV, existsUnique_smooth_genuine_central_character_of_finite C hV ρ hg hsV⟩

set_option backward.isDefEq.respectTransparency false in
/-- Smooth genuine central characters classify the isomorphism classes of
smooth irreducible genuine representations of the cover.

Blueprint: unitary_shimura.abelian_covering_central_character
-/
noncomputable def smoothCentralCharacterEquiv
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G)) :
    letI : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
    let P : ObjectProperty (FDRep ℂ E) := fun σ ↦
      letI : Module ℝ σ := Module.restrictScalars ℝ ℂ σ
      letI : IsScalarTower ℝ ℂ σ := IsScalarTower.restrictScalars ℝ ℂ σ
      Representation.IsIrreducible σ.ρ ∧ C.IsGenuine σ.ρ ∧
        IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ σ) σ.ρ
    let S : Set (Subgroup.center E →* ℂˣ) := {χ |
      (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
        ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))}
    Quotient (isIsomorphicSetoid P.FullSubcategory) ≃ S := by
  let : Fact (IsOpen (Subgroup.center E : Set E)) := ⟨isOpen_center_of_abelian_coveringMap C hp⟩
  have : (Subgroup.center E).FiniteIndex := finiteIndex_center_of_abelian_coveringMap C hp
  refine centralCharacterEquiv C _ _ (fun χ hχ ↦ hχ.1) ?_
  intro σ
  let : Module ℝ σ := Module.restrictScalars ℝ ℂ σ
  let : IsScalarTower ℝ ℂ σ := IsScalarTower.restrictScalars ℝ ℂ σ
  constructor
  · rintro ⟨hσ, hg, hs⟩
    let : Representation.IsIrreducible σ.ρ := hσ
    obtain ⟨χ, hχ, _⟩ := existsUnique_smooth_genuine_central_character_of_finite C _ σ.ρ hg hs
    exact ⟨hσ, ⟨⟨χ, hχ.2⟩, hχ.1⟩⟩
  · rintro ⟨hσ, χ, hχ⟩
    exact ⟨hσ, is_genuine_of_has_central_character C hχ χ.property.1,
      hχ.isSmoothFiniteRepresentation _ χ.property.2⟩

end Langlands.RealCoveringGroups
