import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness

/-! # Transfer of spherical petite Weyl classes and individual multiplicities -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) petiteMultiplicityTransferRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) petiteMultiplicityTransferScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G G' E X E' X' ι ι' Rts U V : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X'] {J : ModelWithCorners ℝ E' X'}
  [Fintype Rts] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) (B H : Subgroup G')
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace H] [ChartedSpace X' H] [LieGroup J ∞ H] [CompactSpace H]
  (Z : ι → GroupLieAlgebra I K) (Z' : ι' → GroupLieAlgebra J H)

set_option quotPrecheck false in
local notation "W[" A "," L "]" =>
  ↥(L ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (L ⊓ Subgroup.normalizer (A : Set _))
set_option quotPrecheck false in
local notation "tr[" A "," L "]" => Representation.trivial ℂ ↥(A ⊓ L) ℂ
local notation "sph[" A "," L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

set_option maxHeartbeats 1800000 in
/-- The two spherical assertions comprise equality of the irreducible
Weyl constituent classes and irreducibility and petiteness of each
whole spherical petite multiplicity under the given Weyl isomorphism.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
def SphericalPetiteClassification (w : W[A, K] ≃* P.weylGroup) : Prop :=
  (∀ (σ : FDRep ℂ W[A, K]) (hσ : Representation.IsIrreducible σ.ρ),
    weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z tr[A, K]
      (trivial_comp_cartan_inclusion A K) ↔
      IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom)) ∧
  ∀ (τ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ),
    compactTypeMk τ hs hi ∈ petiteCompactTypes A K Z tr[A, K] →
    Representation.IsIrreducible sph[A, K, τ.ρ] ∧
      IsPetiteWeylRepresentation P b ((sph[A, K, τ.ρ]).comp w.symm.toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Along an isomorphism of compact normalizer quotients, two-sided
realization of the whole spherical petite multiplicities transports
both the classification of their irreducible constituents and the
individual irreducibility and petiteness assertion.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalPetite_iff_and_individual_of_multiplicityEquivalences
    (q : W[B, H] ≃* W[A, K]) (w : W[B, H] ≃* P.weylGroup)
    (hclass : SphericalPetiteClassification P b B H Z' w)
    (hforward : ∀ (τ : FDRep ℂ K)
      (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hi : Representation.IsIrreducible τ.ρ), compactTypeMk τ hs hi ∈ petiteCompactTypes A K Z tr[A, K] →
      ∃ (υ : FDRep ℂ H) (hs' : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ)
        (hi' : Representation.IsIrreducible υ.ρ), compactTypeMk υ hs' hi' ∈ petiteCompactTypes B H Z' tr[B, H] ∧
        Nonempty (Representation.Equiv ((sph[A, K, τ.ρ]).comp q.toMonoidHom) sph[B, H, υ.ρ]))
    (hreverse : ∀ (υ : FDRep ℂ H)
      (hs : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ)
      (hi : Representation.IsIrreducible υ.ρ), compactTypeMk υ hs hi ∈ petiteCompactTypes B H Z' tr[B, H] →
      ∃ (τ : FDRep ℂ K) (hs' : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
        (hi' : Representation.IsIrreducible τ.ρ), compactTypeMk τ hs' hi' ∈ petiteCompactTypes A K Z tr[A, K] ∧
        Nonempty (Representation.Equiv ((sph[A, K, τ.ρ]).comp q.toMonoidHom) sph[B, H, υ.ρ])) :
    SphericalPetiteClassification P b A K Z (q.symm.trans w) := by
  let wK := q.symm.trans w
  obtain ⟨hclasses, hindividual⟩ := hclass
  constructor
  · intro σ hσ
    let σH : FDRep ℂ W[B, H] := FDRep.of (σ.ρ.comp q.toMonoidHom)
    have hσH : Representation.IsIrreducible σH.ρ :=
      (irreducible_comp_surjective_iff q.toMonoidHom q.surjective σ.ρ).mpr hσ
    have hpetite := hclasses σH hσH
    change _ ↔ IsPetiteWeylRepresentation P b (σ.ρ.comp wK.symm.toMonoidHom) at hpetite
    rw [← hpetite]
    rw [weylTypeMk_mem_petiteWeylConstituents_iff, weylTypeMk_mem_petiteWeylConstituents_iff]
    constructor
    · rintro ⟨τ, hs, hi, hp, i, hinj⟩
      obtain ⟨υ, hu, hi', hp', ⟨e⟩⟩ := hforward τ hs hi hp
      let j : IntertwiningMap σH.ρ ((sph[A, K, τ.ρ]).comp q.toMonoidHom) :=
        ⟨i.toLinearMap, fun x ↦ i.isIntertwining' (q x)⟩
      exact ⟨υ, hu, hi', hp', e.toIntertwiningMap.comp j, e.injective.comp hinj⟩
    · rintro ⟨υ, hs, hi, hp, i, hinj⟩
      obtain ⟨τ, ht, hi', hp', ⟨e⟩⟩ := hreverse υ hs hi hp
      let j := e.symm.toIntertwiningMap.comp i
      let jK : IntertwiningMap σ.ρ sph[A, K, τ.ρ] :=
        ⟨j.toLinearMap, fun x ↦ by
          obtain ⟨y, rfl⟩ := q.surjective x
          exact j.isIntertwining' y⟩
      exact ⟨τ, ht, hi', hp', jK, e.symm.injective.comp hinj⟩
  · intro τ hs hi hp
    obtain ⟨υ, hu, hi', hp', ⟨e⟩⟩ := hforward τ hs hi hp
    obtain ⟨hirr, hpetite⟩ := hindividual υ hu hi' hp'
    let := hirr
    exact ⟨(irreducible_comp_surjective_iff q.toMonoidHom q.surjective sph[A, K, τ.ρ]).mp
      (irreducible_of_representationEquiv e),
      petiteWeyl_of_equiv_pullback P b e w.symm.toMonoidHom hpetite⟩

end Langlands.RealCoveringGroups
