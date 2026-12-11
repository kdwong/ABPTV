import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite

/-! # Smoothness for a prescribed character of an open centre

On each right coset of an open subgroup, a function covariant by a character
is determined by its value on one representative. A smooth character
therefore makes such a function smooth on the ambient group.

The home entry is `unitary_shimura.abelian_covering_central_character`.
-/

open CategoryTheory
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace

variable {W H E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [Group E] [TopologicalSpace E] [ChartedSpace H E] [LieGroup I ∞ E]

set_option backward.isDefEq.respectTransparency false in
/-- A function covariant by a smooth character of an open subgroup is smooth. -/
theorem contMDiff_of_openSubgroup_character_covariance
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] (Z : Subgroup E) [hZ : Fact (IsOpen (Z : Set E))]
    (χ : Z →* ℂˣ) (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Z ↦ (χ z : ℂ)))
    (f : E → V) (hf : ∀ (z : Z) (g : E), f ((z : E) * g) = (χ z : ℂ) • f g) :
    ContMDiff I 𝓘(ℝ, V) ∞ f := by
  intro g
  let a : E → E := fun x ↦ x * g⁻¹
  have ha : ContMDiff I I ∞ a := contMDiff_id.mul contMDiff_const
  let U : TopologicalSpace.Opens E := ⟨a ⁻¹' (Z : Set E), hZ.out.preimage ha.continuous⟩
  let O : TopologicalSpace.Opens E := ⟨(Z : Set E), hZ.out⟩
  let z : U → Z := fun u ↦ ⟨a (u : E), u.property⟩
  have hz : ContMDiff I I ∞ z := by
    apply (ContMDiff.subtypeVal_comp_iff O (show U → O from z)).mp
    exact ha.comp (contMDiff_subtype_val (I := I) (U := U) (n := ∞))
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun u : U ↦ f (u : E)) := by
    have hEq : (fun u : U ↦ f (u : E)) = fun u ↦ (χ (z u) : ℂ) • f g := by
      funext u
      have hu : (z u : E) * g = u := by simp [z, a, mul_assoc]
      exact (congrArg f hu).symm.trans (hf (z u) g)
    rw [hEq]
    let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight (f g)
    exact (L.restrictScalars ℝ).contMDiff.comp (hχ.comp hz)
  let u : U := ⟨g, by change g * g⁻¹ ∈ Z; simp⟩
  exact (contMDiffAt_subtype_iff (U := U) (x := u)).mp (hs u)

/-- Algebraic coinduction from a smooth character of the open centre consists
of smooth functions. -/
theorem contMDiff_coindV_of_central_character
    [Fact (IsOpen (Subgroup.center E : Set E))] (χ : Subgroup.center E →* ℂˣ)
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)))
    (f : Representation.coindV (Subgroup.center E).subtype (centralCharacterRepresentation χ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : E ↦ f.1 g) := by
  apply contMDiff_of_openSubgroup_character_covariance (Subgroup.center E) χ hχ
  exact fun z g ↦ (f.2 z g).trans (centralCharacterRepresentation_apply χ z (f.1 g))

/-- At a finite-index open centre, the smooth coinduced space of a smooth
central character is the whole algebraic coinduced space. Every vector is
finite under restriction to any subgroup because the entire space is finite-dimensional. -/
theorem smoothFiniteCoinducedSubrepresentation_eq_top_of_central_character
    {K : Type*} [Monoid K] (i : K →* E) [(Subgroup.center E).FiniteIndex]
    [Fact (IsOpen (Subgroup.center E : Set E))] (χ : Subgroup.center E →* ℂˣ)
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))) :
    smoothFiniteCoinducedSubrepresentation I i (Subgroup.center E).subtype
      (centralCharacterRepresentation χ) = ⊤ := by
  let U := Representation.coindV (Subgroup.center E).subtype (centralCharacterRepresentation χ)
  have : FiniteDimensional ℂ U := finiteDimensional_coind_of_finiteIndex (Subgroup.center E) _
  apply top_unique
  intro f _
  refine ⟨contMDiff_coindV_of_central_character χ hχ f, ⟨⊤, ?_, ?_⟩⟩
  · trivial
  · change Module.Finite ℂ (⊤ : Submodule ℂ U)
    infer_instance

/-- A finite-dimensional representation with a smooth central character has
smooth orbit maps when the centre is open. -/
theorem HasCentralCharacter.isSmoothFiniteRepresentation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) {ρ : Representation ℂ E V}
    [Fact (IsOpen (Subgroup.center E : Set E))] {χ : Subgroup.center E →* ℂˣ}
    (hρ : HasCentralCharacter ρ χ)
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ))) :
    IsSmoothFiniteRepresentation (I := I) hV ρ := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff (I := I) hV ρ e).mpr
  intro v
  apply contMDiff_of_openSubgroup_character_covariance (Subgroup.center E) χ hχ
  intro z g
  rw [map_mul, Module.End.mul_apply, hρ z, map_smul]

omit [LieGroup I ∞ E] in
/-- The central character of a nonzero smooth finite-dimensional
representation is smooth on the open centre. -/
theorem HasCentralCharacter.contMDiff_of_isSmoothFiniteRepresentation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Nontrivial V] (hV : Module.Finite ℂ V) {ρ : Representation ℂ E V}
    [hZ : Fact (IsOpen (Subgroup.center E : Set E))] {χ : Subgroup.center E →* ℂˣ}
    (hρ : HasCentralCharacter ρ χ) (hs : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : Subgroup.center E ↦ (χ z : ℂ)) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hs' := (isSmoothFiniteRepresentation_iff_contMDiff (I := I) hV ρ e).mp hs
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hev : e v ≠ 0 := fun h ↦ hv (e.injective (h.trans (map_zero e).symm))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hev
  let lR := (l.restrictScalars ℝ).toContinuousLinearMap
  let O : TopologicalSpace.Opens E := ⟨Subgroup.center E, hZ.out⟩
  have hi : ContMDiff I I ∞ (fun z : Subgroup.center E ↦ (z : E)) :=
    contMDiff_subtype_val (U := O)
  have hls : ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun z : Subgroup.center E ↦ l (e (ρ (z : E) v))) :=
    lR.contMDiff.comp ((hs' v).comp hi)
  have heq : (fun z : Subgroup.center E ↦ l (e (ρ (z : E) v))) = fun z ↦ (χ z : ℂ) := by
    funext z
    rw [hρ z, map_smul, map_smul, hl, smul_eq_mul, mul_one]
  rwa [heq] at hls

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
/-- An irreducible smooth locally finite representation is finite-dimensional
and has smooth orbit maps on its whole space. -/
theorem IsSmoothLocallyFinite.exists_isSmoothFiniteRepresentation_of_irreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {ρ : Representation ℂ E V} [ρ.IsIrreducible]
    (hs : IsSmoothLocallyFinite (I := I) ρ) :
    ∃ hV : Module.Finite ℂ V, IsSmoothFiniteRepresentation (I := I) hV ρ := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hvU, hU, hsU⟩ := hs v
  have hsU : IsSmoothFiniteRepresentation (I := I) hU U.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hU U.toRepresentation hsU
  have hne : U ≠ ⊥ := by
    intro h
    have hbot : v ∈ (⊥ : Subrepresentation ρ) := h ▸ hvU
    change v = 0 at hbot
    exact hv hbot
  have htop := (eq_bot_or_eq_top U).resolve_left hne
  subst U
  let e : (⊤ : Subrepresentation ρ).toSubmodule ≃ₗ[ℂ] V := Submodule.topEquiv
  have hV : Module.Finite ℂ V := Module.Finite.of_surjective e.toLinearMap e.surjective
  let b := (Module.finBasis ℂ V).equivFun
  refine ⟨hV, (isSmoothFiniteRepresentation_iff_contMDiff hV ρ b).mpr ?_⟩
  intro x
  obtain ⟨w, rfl⟩ := e.surjective x
  exact (isSmoothFiniteRepresentation_iff_contMDiff hU _ (e.trans b)).mp hsU w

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
  obtain ⟨hV, hsV⟩ := hs.exists_isSmoothFiniteRepresentation_of_irreducible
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
