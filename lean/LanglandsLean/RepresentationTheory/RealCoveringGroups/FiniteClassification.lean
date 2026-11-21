import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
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

/-- An irreducible complex representation of a finite group is finite-dimensional. -/
theorem finite_dimensional_of_irreducible {E V : Type*} [Group E] [Finite E]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ E V)
    [Representation.IsIrreducible σ] : FiniteDimensional ℂ V := by
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[E] σ.asModule
  obtain ⟨m, hm⟩ := exists_ne (0 : σ.asModule)
  have : FiniteDimensional ℂ σ.asModule :=
    FiniteDimensional.of_surjective
      ((LinearMap.toSpanSingleton ℂ[E] σ.asModule m).restrictScalars ℂ)
      (IsSimpleModule.toSpanSingleton_surjective ℂ[E] hm)
  exact Module.Finite.equiv σ.asModuleEquiv

/-- An irreducible representation with central character is finite-dimensional
when the center has finite index. The orbit of a nonzero vector is spanned by
its translates by representatives of the quotient by the center. -/
theorem finiteDimensional_of_irreducible_of_central_character
    {E V : Type*} [Group E] [(Subgroup.center E).FiniteIndex]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ E V)
    [Representation.IsIrreducible σ] {χ : Subgroup.center E →* ℂˣ}
    (hχ : HasCentralCharacter σ χ) : FiniteDimensional ℂ V := by
  classical
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[E] σ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.asModule)
  let Q := E ⧸ Subgroup.center E
  have hQ : ∀ q : Q, ∃ g : E, (g : Q) = q := QuotientGroup.mk_surjective
  choose s hs using hQ
  let w := σ.asModuleEquiv v
  let L : Submodule ℂ V := Submodule.span ℂ (Set.range fun q : Q ↦ σ (s q) w)
  have hmem (g : E) : σ g w ∈ L := by
    let z : Subgroup.center E := ⟨(s (g : Q))⁻¹ * g, QuotientGroup.eq.mp (hs _)⟩
    have hg : s (g : Q) * (z : E) = g := by simp [z]
    rw [← hg, map_mul, Module.End.mul_apply, hχ z, map_smul]
    exact L.smul_mem _ (Submodule.subset_span ⟨(g : Q), rfl⟩)
  have hspan (a : ℂ[E]) : σ.asAlgebraHom a w ∈ L := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using L.zero_mem
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact L.add_mem ha hb
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
      exact L.smul_mem c (hmem g)
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective ℂ[E] hv
      (σ.asModuleEquiv.symm x)
    change a • v = σ.asModuleEquiv.symm x at ha
    have hax := congrArg σ.asModuleEquiv ha
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] at hax
    exact hax ▸ hspan a
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact FiniteDimensional.of_surjective L.subtype
    (fun x ↦ ⟨⟨x, hL.symm ▸ Submodule.mem_top⟩, rfl⟩)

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

/-- The finite-group specialization of ABPTV Proposition 2.2, including existence,
uniqueness up to equivalence, the dimension formula, and the induced decomposition.

Blueprint: unitary_shimura.finite_central_character
-/
theorem finite_central_character_spec [Fintype E]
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
        (Representation.directSum (fun _ : Fin (Module.finrank ℂ π) ↦ π.ρ))) :=
  central_character_spec_of_finiteIndex C χ hχz

/-- For an abelian Lie group with finite component group, genuine central
characters classify finite-dimensional genuine irreducible representations
of a double cover. The formula for induction uses algebraic induction. -/
theorem abelian_covering_central_character_spec
    [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup G] [IsTopologicalGroup E]
    [T2Space E] [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    (∀ σ : FDRep ℂ E, Representation.IsIrreducible σ.ρ → C.IsGenuine σ.ρ →
      ∃! χ : Subgroup.center E →* ℂˣ,
        HasCentralCharacter σ.ρ χ ∧ (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1) ∧
    ∀ (χ : Subgroup.center E →* ℂˣ), (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 →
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
  have : (Subgroup.center E).FiniteIndex := finiteIndex_center_of_abelian_coveringMap C hp
  constructor
  · intro σ hσ hg
    let ρ : Representation ℂ E σ := σ.ρ
    let : ρ.IsIrreducible := hσ
    have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[E] ρ.asModule
    have : Nontrivial σ := ρ.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨χ, hχ⟩ := exists_has_central_character_of_irreducible σ.ρ
    refine ⟨χ, ⟨hχ, ?_⟩, fun ψ hψ ↦ hψ.1.eq hχ⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : σ)
    apply smul_left_injective ℂ hv
    exact (hχ ⟨C.z, z_mem_center C⟩ v).symm.trans (by
      simpa only [neg_smul, one_smul] using hg v)
  · exact central_character_spec_of_finiteIndex C

end Langlands.RealCoveringGroups
