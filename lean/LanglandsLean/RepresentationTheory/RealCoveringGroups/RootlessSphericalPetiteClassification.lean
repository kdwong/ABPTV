import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # The spherical petite assertions when the root set is empty -/

noncomputable section

open Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {G E X ι R U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Fintype R] [IsEmpty R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  (Z : ι → GroupLieAlgebra I K)

local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "W" => ↥N ⧸ A.subgroupOf N
local notation "tK" => Representation.trivial ℂ K ℂ
local notation "tW" => Representation.trivial ℂ W ℂ
set_option quotPrecheck false in
local notation "tM" => Representation.trivial ℂ ↥(A ⊓ K) ℂ
local notation "sph[" r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- When the root set is empty and the compact group lies in the splitting
Cartan, the compact normalizer quotient is trivial and both spherical
petite assertions hold for every base.

Blueprint: unitary_shimura.rootless_spherical_petite_classification
-/
theorem exists_rootless_sphericalPetiteClassification (hKA : K ≤ A) :
    ∃ w : W ≃* P.weylGroup, ∀ b : P.Base, SphericalPetiteClassification P b A K Z w := by
  have eq_one (x : W) : x = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff g).mpr (hKA g.property.1)
  have hP : P.weylGroup = ⊥ := by
    rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  have eq_one' (g : P.weylGroup) : g = 1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (hP ▸ g.property)
  let w : W ≃* P.weylGroup :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun x ↦ (eq_one x).symm
      right_inv := fun x ↦ (eq_one' x).symm
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  refine ⟨w, fun b ↦ ?_⟩
  have petite {D : Type} [AddCommGroup D] [Module ℂ D]
      (r : Representation ℂ P.weylGroup D) : IsPetiteWeylRepresentation P b r :=
    ⟨fun i ↦ isEmptyElim i, fun S ↦ isEmptyElim S.short⟩
  constructor
  · intro σ hσ
    refine ⟨fun _ ↦ petite _, fun _ ↦ ?_⟩
    letI := hσ
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial ℂ[W] _
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : σ)
    let j : IntertwiningMap tW σ.ρ :=
      ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v, fun g ↦ by
        simp only [eq_one g, map_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]⟩
    have hj : Function.Injective j := (injective_iff_map_eq_zero j).mpr fun z hz ↦
      (smul_eq_zero.mp (show z • v = 0 from hz)).resolve_right hv
    have hj₀ : j ≠ 0 := by
      intro h
      have hzero : j 1 = 0 := by simp [h]
      exact hv (by simpa only [show j 1 = (1 : ℂ) • v from rfl, one_smul] using hzero)
    let e := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
    have hm := trivialWeylType_mem_sphericalPetiteWeylConstituents A K Z
    obtain ⟨τ, hs, hi, hτ, f, hf⟩ :=
      (weylTypeMk_mem_petiteWeylConstituents_iff A K Z tM (trivial_comp_cartan_inclusion A K)
        (FDRep.of tW) trivialComplexRepresentation_irreducible).mp hm
    exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z tM
      (trivial_comp_cartan_inclusion A K) σ hσ).mpr
      ⟨τ, hs, hi, hτ, f.comp e.symm.toIntertwiningMap, hf.comp e.symm.injective⟩
  · intro τ hs hi hp
    obtain ⟨_, f, hf⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z tM τ hs hi).mp hp
    let j : IntertwiningMap tK τ.ρ :=
      ⟨f.toLinearMap, fun g ↦ f.isIntertwining' ⟨g.val, hKA g.property, g.property⟩⟩
    have hj : Function.Injective j := hf
    have hj₀ : j ≠ 0 := by
      intro h
      exact one_ne_zero (hj (by simp [h]) : (1 : ℂ) = 0)
    letI := hi
    let e := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
    let es := (compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) e).symm.trans
      (sphericalCompactMultiplicityTrivialEquiv A K)
    letI : IsIrreducible tW := trivialComplexRepresentation_irreducible
    exact ⟨irreducible_of_representationEquiv es, petite _⟩

set_option backward.isDefEq.respectTransparency false in
/-- In the root-free case with finite compact group, both assertions
hold for every character of the compact Cartan intersection.

Blueprint: unitary_shimura.rootless_spherical_petite_classification
-/
theorem exists_rootless_petiteWeylClassification
    [T1Space K] [Finite K] (hKA : K ≤ A) :
    ∃ w : W ≃* P.weylGroup,
      ∀ δ : ↥(A ⊓ K) →* ℂˣ,
        ∃ (κ : K →* ℂˣ)
          (hκ : κ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ),
          let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
          let μ₀ := scalarCharacterTwist κ (1 : Representation ℂ K ℂ)
          let δR := scalarCharacterTwist δ (1 : Representation ℂ ↥(A ⊓ K) ℂ)
          let hδ : μ₀.comp iM = δR := by
            change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) = _
            rw [hκ]
          ∀ b : P.Base, PetiteWeylClassification P b A K Z w hδ := by
  obtain ⟨w, hc⟩ := exists_rootless_sphericalPetiteClassification P A K Z hKA
  let e : ↥(A ⊓ K) ≃* K :=
    { toFun := Subgroup.inclusion inf_le_right
      invFun := fun g ↦ ⟨g.val, hKA g.property, g.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨w, fun δ ↦ ?_⟩
  let κ := δ.comp e.symm.toMonoidHom
  have hκ : κ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ := by
    apply MonoidHom.ext
    intro m
    exact congrArg δ (e.symm_apply_apply m)
  refine ⟨κ, hκ, ?_⟩
  intro iM μ₀ δR hδ b
  have ho : IsOpen (κ.ker : Set K) := isOpen_discrete _
  have transfer (δ' : ↥(A ⊓ K) →* ℂˣ) (hκ' : κ.comp iM = δ') :
      PetiteWeylClassification P b A K Z w
        (show μ₀.comp iM = scalarCharacterTwist δ' (1 : Representation ℂ ↥(A ⊓ K) ℂ) by
          change scalarCharacterTwist (κ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ) = _
          rw [hκ']) := by
    subst δ'
    exact petiteWeylClassification_of_openKernel P b A K Z w κ ho (hc b)
  exact transfer δ hκ

end Langlands.RealCoveringGroups
