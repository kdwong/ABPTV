import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFiniteSubrepresentations
import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.CentralCharacterExistence
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.OpenSubgroupLieStructure
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SmoothFiniteCoinduction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinite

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

end Langlands.RealCoveringGroups
