import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel

/-! # The trivial spherical compact type

Home node: unitary_shimura.trivial_spherical_petite_type.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G : Type*} [Group G]

/-- The trivial representation on the complex field is irreducible.

Blueprint: unitary_shimura.trivial_spherical_petite_type
-/
theorem trivialComplexRepresentation_irreducible :
    IsIrreducible (Representation.trivial ℂ G ℂ) := by
  let r := Representation.trivial ℂ G ℂ
  let : Nontrivial (Subrepresentation r) := ⟨⊥, ⊤, fun h ↦
    bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun P ↦ ?_⟩
  by_cases h : P.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hone : (1 : ℂ) ∈ P.toSubmodule := by
      simpa [smul_eq_mul, hne] using P.toSubmodule.smul_mem v⁻¹ hv
    apply top_unique
    intro z _
    simpa using P.toSubmodule.smul_mem z hone

section Differential

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace G] [ChartedSpace B G]

/-- All orbit maps of the trivial complex representation are smooth.

Blueprint: unitary_shimura.trivial_spherical_petite_type
-/
theorem trivialComplexRepresentation_smooth :
    IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ ℂ)
      (Representation.trivial ℂ G ℂ) := by
  apply (isSmoothFiniteRepresentation_iff_contMDiff _ _
    (LinearEquiv.refl ℂ ℂ)).mpr
  intro v
  simpa only [Representation.trivial_apply, Module.End.one_apply, LinearEquiv.refl_apply]
    using (contMDiff_const (c := v) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : G ↦ v))

/-- The trivial compact representation has level zero for every family of
compact tangent vectors.

Blueprint: unitary_shimura.trivial_spherical_petite_type
-/
theorem trivialComplexRepresentation_level_zero {α : Type*}
    (Z : α → GroupLieAlgebra I G) :
    HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ ℂ)
      (Representation.trivial ℂ G ℂ) (trivialComplexRepresentation_smooth (I := I)) Z 0 := by
  let r := Representation.trivial ℂ G ℂ
  let hV : Module.Finite ℂ ℂ := inferInstance
  have hsm : IsSmoothFiniteRepresentation (I := I) hV r :=
    trivialComplexRepresentation_smooth (I := I) (G := G)
  have hX (X : GroupLieAlgebra I G) :
      imaginaryFiniteRepresentationDifferential hV r hsm X = 0 := by
    apply LinearMap.ext
    intro v
    have hd := finiteOrbitDerivative_map hV r (LinearEquiv.refl ℂ ℂ) hsm v X
    have he : (fun g : G ↦ (LinearEquiv.refl ℂ ℂ) (r g v)) = fun _ ↦ v := by
      funext g
      rfl
    rw [he, mfderiv_const] at hd
    have hzero : finiteOrbitDerivative hV r v X = 0 := hd
    simp only [imaginaryFiniteRepresentationDifferential_apply,
      hzero, smul_zero, LinearMap.zero_apply]
  refine ⟨le_rfl, fun i b hb ↦ ?_⟩
  change (imaginaryFiniteRepresentationDifferential hV r hsm (Z i)).HasEigenvalue b at hb
  rw [hX] at hb
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  have hv' : b • v = 0 := hv.apply_eq_smul.symm
  have he : b = 0 := (smul_eq_zero.mp hv').resolve_right hv.2
  simp [he]

end Differential

section Weyl

variable (A K : Subgroup G)

local notation "N" => K ⊓ Subgroup.normalizer A
local notation "S" => A.subgroupOf (K ⊓ Subgroup.normalizer A)
local notation "r" => Representation.trivial ℂ K ℂ
set_option quotPrecheck false in
local notation "δ" => Representation.trivial ℂ ↥(A ⊓ K) ℂ

/-- Evaluation at one identifies the spherical multiplicity of the
trivial compact representation with the trivial Weyl representation.

Blueprint: unitary_shimura.trivial_spherical_petite_type
-/
def sphericalCompactMultiplicityTrivialEquiv :
    Representation.Equiv
      (compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A K))
      (Representation.trivial ℂ (↥N ⧸ S) ℂ) := by
  let C := CompactMultiplicity A K δ r
  let e : C ≃ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f 1
      invFun := fun a ↦
        { toLinearMap := a • LinearMap.id
          isIntertwining' := fun m ↦ by
            apply LinearMap.ext
            intro z
            rfl }
      left_inv := fun f ↦ by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro z
        change f 1 * z = f z
        simpa [smul_eq_mul, mul_comm] using (map_smul f z (1 : ℂ)).symm
      right_inv := fun a ↦ by
        change a * 1 = a
        exact mul_one a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Representation.Equiv.mk e ?_
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  apply LinearMap.ext
  intro f
  change compactMultiplicityRepresentation (trivial_comp_cartan_inclusion A K)
    (QuotientGroup.mk n) f 1 = f 1
  rw [compactMultiplicityRepresentation_apply]
  rfl


section Petite

variable {E B α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace ↥K] [ChartedSpace B ↥K] [LieGroup I ∞ ↥K] [CompactSpace ↥K]

/-- The trivial compact type is spherical and petite for every
compact tangent family. -/
theorem trivialCompactType_mem_sphericalPetiteCompactTypes
    (Z : α → GroupLieAlgebra I K) :
    let μ := FDRep.of r
    let hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ μ) μ.ρ :=
      trivialComplexRepresentation_smooth (I := I) (G := ↥K)
    let hi : IsIrreducible μ.ρ := trivialComplexRepresentation_irreducible
    compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z δ := by
  intro μ hs hi
  apply (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hs hi).mpr
  refine ⟨(hasCompactTypeLevelAtMost_mk Z 2 μ hs hi).mpr ?_, ?_⟩
  · exact (trivialComplexRepresentation_level_zero Z).mono (by norm_num)
  · exact ⟨IntertwiningMap.id δ, fun _ _ h ↦ h⟩

/-- The trivial Weyl class belongs to the spherical petite constituent
set for every specified compact tangent family.

Blueprint: unitary_shimura.trivial_spherical_petite_type
-/
theorem trivialWeylType_mem_sphericalPetiteWeylConstituents
    (Z : α → GroupLieAlgebra I K) :
    let σ := FDRep.of (Representation.trivial ℂ (↥N ⧸ S) ℂ)
    weylTypeMk A K σ trivialComplexRepresentation_irreducible ∈
      petiteWeylConstituents A K Z δ (trivial_comp_cartan_inclusion A K) := by
  intro σ
  let μ := FDRep.of r
  have hs : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ μ) μ.ρ :=
    trivialComplexRepresentation_smooth (I := I) (G := ↥K)
  have hi : IsIrreducible μ.ρ := trivialComplexRepresentation_irreducible
  have hμ := trivialCompactType_mem_sphericalPetiteCompactTypes A K Z
  let e := (sphericalCompactMultiplicityTrivialEquiv A K).symm
  exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ
    (trivial_comp_cartan_inclusion A K) σ trivialComplexRepresentation_irreducible).mpr
    ⟨μ, hs, hi, hμ, e.toIntertwiningMap, e.injective⟩

end Petite

end Weyl

end Langlands.RealCoveringGroups
