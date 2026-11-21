import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicityImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! # The spherical petite classification under a diffeomorphic compact image -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactImagePetiteRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactImagePetiteScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G G' E X E' X' ι : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X'] {J : ModelWithCorners ℝ E' X'}
  (A K : Subgroup G) (B L : Subgroup G')
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace L] [ChartedSpace X' L] [LieGroup J ∞ L] [CompactSpace L]

set_option quotPrecheck false in
local notation "tr[" D "," H "]" => Representation.trivial ℂ ↥(D ⊓ H) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem sphericalPetite_pullback_of_cartan
    (p : L →* K) (hp : Function.Surjective p) (hs : ContMDiff J I ∞ p)
    (hm : ∀ x : ↥(B ⊓ L), ∃ y : ↥(A ⊓ K), p ⟨x.val, x.property.2⟩ = ⟨y.val, y.property.2⟩)
    (γ : ι → ℝ → K) (η : ι → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (γ₀ : ∀ i, γ i 0 = 1) (η₀ : ∀ i, η i 0 = 1)
    (he : ∀ i t, p (η i t) = γ i t)
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ) :
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (γ₀ i)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (η i) (η₀ i)
    let υ : FDRep ℂ L := FDRep.of (τ.ρ.comp p)
    let hυ : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ := hτ.comp p hs
    let hir : Representation.IsIrreducible υ.ρ :=
      (irreducible_comp_surjective_iff p hp τ.ρ).mpr hi
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A K Z tr[A, K] →
      compactTypeMk υ hυ hir ∈ petiteCompactTypes B L Z' tr[B, L] := by
  intro Z Z' υ hυ hir hpetite
  obtain ⟨hl, j, hj⟩ :=
    (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[A, K] τ hτ hi).mp hpetite
  have ht := (hasCompactTypeLevelAtMost_mk Z 2 τ hτ hi).mp hl
  have ht' := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance
    τ.ρ hτ p hs id γ η hγ hη γ₀ η₀ he 2 ht
  let j' : IntertwiningMap tr[B, L]
      (υ.ρ.comp (Subgroup.inclusion (inf_le_right : B ⊓ L ≤ L))) :=
    ⟨j.toLinearMap, fun x ↦ by
      obtain ⟨y, hy⟩ := hm x
      change LinearMap.comp j.toLinearMap 1 = (τ.ρ (p ⟨x.val, x.property.2⟩)).comp j.toLinearMap
      rw [hy]
      exact j.isIntertwining' y⟩
  exact (compactTypeMk_mem_petiteCompactTypes_iff B L Z' tr[B, L] υ hυ hir).mpr
    ⟨(hasCompactTypeLevelAtMost_mk Z' 2 υ hυ hir).mpr ht', j', hj⟩

variable {Rts U V : Type*} [Fintype Rts]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A compact subgroup and its smooth isomorphic image have the same
two spherical petite assertions, with the quotient map on normalizer
representatives induced by the original homomorphism.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalPetite_iff_and_individual_of_compact_image
    (f : G' →* G) (hf : Function.Injective f)
    [TopologicalSpace ↥(L.map f)] [ChartedSpace X ↥(L.map f)]
    [LieGroup I ∞ ↥(L.map f)] [CompactSpace ↥(L.map f)]
    (hn : Subgroup.normalizer (A.comap f : Set G') = (Subgroup.normalizer (A : Set G)).comap f)
    (he : ContMDiff J I ∞ (L.equivMapOfInjective f hf))
    (hei : ContMDiff I J ∞ (L.equivMapOfInjective f hf).symm)
    (γ : ι → ℝ → ↥(L.map f)) (η : ι → ℝ → L)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (η i))
    (γ₀ : ∀ i, γ i 0 = 1) (η₀ : ∀ i, η i 0 = 1)
    (hcurve : ∀ i t, L.equivMapOfInjective f hf (η i t) = γ i t) :
    let D := A.comap f
    let H := L.map f
    let N := L ⊓ Subgroup.normalizer (D : Set G')
    let N' := H ⊓ Subgroup.normalizer (A : Set G)
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (γ₀ i)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (η i) (η₀ i)
    ∃ q : N ⧸ D.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ w : N ⧸ D.subgroupOf N ≃* P.weylGroup,
        SphericalPetiteClassification P b D L Z' w →
        SphericalPetiteClassification P b A H Z (q.symm.trans w) := by
  intro D H N N' Z Z'
  let e := L.equivMapOfInjective f hf
  obtain ⟨q, hq, hmult⟩ := exists_sphericalCompactMultiplicityEquiv_of_image f A L hn
  have hm (x : ↥(D ⊓ L)) : ∃ y : ↥(A ⊓ H),
      e ⟨x.val, x.property.2⟩ = ⟨y.val, y.property.2⟩ := by
    exact ⟨⟨f x.val, x.property.1, x.val, x.property.2, rfl⟩, rfl⟩
  have hmi (y : ↥(A ⊓ H)) : ∃ x : ↥(D ⊓ L),
      e.symm ⟨y.val, y.property.2⟩ = ⟨x.val, x.property.2⟩ := by
    obtain ⟨x, hx, heq⟩ := y.property.2
    have hxD : x ∈ D := by
      change f x ∈ A
      rw [heq]
      exact y.property.1
    refine ⟨⟨x, hxD, hx⟩, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext heq.symm
  refine ⟨q, hq, fun w hclass ↦
    sphericalPetite_iff_and_individual_of_multiplicityEquivalences P b A H D L Z Z'
      q w hclass ?_ ?_⟩
  · intro τ hτ hi hp
    refine ⟨FDRep.of (τ.ρ.comp e.toMonoidHom), hτ.comp _ he,
      (irreducible_comp_surjective_iff e.toMonoidHom e.surjective τ.ρ).mpr hi, ?_,
      hmult τ τ.ρ⟩
    exact sphericalPetite_pullback_of_cartan A H D L e.toMonoidHom e.surjective he
      hm γ η hγ hη γ₀ η₀ hcurve τ hτ hi hp
  · intro υ hυ hi hp
    let τ : FDRep ℂ H := FDRep.of (υ.ρ.comp e.symm.toMonoidHom)
    have hecurve (i : ι) (t : ℝ) : e.symm (γ i t) = η i t := by
      rw [← hcurve, e.symm_apply_apply]
    obtain ⟨s⟩ := hmult υ τ.ρ
    have heρ : τ.ρ.comp (f.subgroupMap L) = υ.ρ := by
      apply MonoidHom.ext
      intro x
      change υ.ρ (e.symm (e x)) = υ.ρ x
      rw [e.symm_apply_apply]
    refine ⟨τ, hυ.comp _ hei,
      (irreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective υ.ρ).mpr hi, ?_,
      ⟨heρ ▸ s⟩⟩
    exact sphericalPetite_pullback_of_cartan D L A H e.symm.toMonoidHom e.symm.surjective hei
      hmi η γ hη hγ η₀ γ₀ hecurve υ hυ hi hp

end Langlands.RealCoveringGroups
