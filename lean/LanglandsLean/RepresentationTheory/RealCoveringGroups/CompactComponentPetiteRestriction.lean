import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactComponentCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants

/-! # Spherical petite multiplicities under compact restriction -/

noncomputable section

open Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

local instance (priority := 25) componentPetiteRestrictionRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) componentPetiteRestrictionScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G E X F Y ι : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] {J : ModelWithCorners ℝ F Y}
  (A K H : Subgroup G)
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace H] [ChartedSpace Y H] [LieGroup J ∞ H] [CompactSpace H] [T2Space H]
  [Finite ↥(A ⊓ K)] [Finite ↥(A ⊓ H)]

set_option quotPrecheck false in
local notation "tr[" L "]" => Representation.trivial ℂ ↥(A ⊓ L) ℂ
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Restricting a spherical petite type to the compact subgroup gives
a spherical petite summand. If the nonzero spherical petite
multiplicities there are irreducible, this summand gives the entire
original multiplicity under the induced identification of quotients.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_sphericalPetiteRestriction_equiv_of_irreducible
    (hHK : H ≤ K) (hinc : ContMDiff J I ∞ (Subgroup.inclusion hHK))
    (hprod : ∀ k : K, ∃ m : ↥(A ⊓ K), ∃ h : H, (m : G) * (h : G) = (k : G))
    (γ : ι → ℝ → K) (β : ι → ℝ → H)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (β i))
    (hγ₀ : ∀ i, γ i 0 = 1) (hβ₀ : ∀ i, β i 0 = 1)
    (he : ∀ i t, Subgroup.inclusion hHK (β i t) = γ i t) :
    let Z := fun i ↦ rootCompactGenerator (I := I) (γ i) (hγ₀ i)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (β i) (hβ₀ i)
    (∀ (υ : FDRep ℂ H) (hs : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ)
      (hi : IsIrreducible υ.ρ), compactTypeMk υ hs hi ∈ petiteCompactTypes A H Z' tr[H] →
        IsIrreducible sph[H, υ.ρ]) →
    ∀ (τ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hi : IsIrreducible τ.ρ), compactTypeMk τ hs hi ∈ petiteCompactTypes A K Z tr[K] →
    ∃ (υ : FDRep ℂ H) (hs' : IsSmoothFiniteRepresentation (I := J) inferInstance υ.ρ)
      (hi' : IsIrreducible υ.ρ), compactTypeMk υ hs' hi' ∈ petiteCompactTypes A H Z' tr[H] ∧
      Nonempty (Representation.Equiv
        ((sph[K, τ.ρ]).comp (compactComponentNormalizerQuotientEquiv A K H hHK hprod).toMonoidHom)
        sph[H, υ.ρ]) := by
  classical
  intro Z Z' hind τ hs hi hp
  let := hi
  let M := A ⊓ K
  let : Fintype M := Fintype.ofFinite _
  let : Fintype ↥(A ⊓ H) := Fintype.ofFinite _
  obtain ⟨hl, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[K] τ hs hi).mp hp
  have hlevel := (hasCompactTypeLevelAtMost_mk Z 2 τ hs hi).mp hl
  let r : Representation ℂ H τ := τ.ρ.comp (Subgroup.inclusion hHK)
  let ψ := τ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))
  have hn : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
  have hfix (m : M) : ψ m (j 1) = j 1 := (j.isIntertwining _ _ m 1).symm
  let : Nontrivial (CompactMultiplicity A K tr[K] τ.ρ) :=
    nontrivial_trivial_intertwiningMap_of_fixed ψ (j 1) hn hfix
  obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity A K tr[K] τ.ρ)
  have hrs : IsSmoothFiniteRepresentation (I := J) (inferInstance : Module.Finite ℂ τ) r :=
    hs.comp _ hinc
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup J ∞
  let : IsSemisimpleRepresentation r := isSemisimpleRepresentation_of_smoothFinite _ r hrs
  obtain ⟨S, hir, u, hu, hfu⟩ := exists_spherical_irreducible_restriction_summand A K H hHK τ.ρ f hf
  let r' := Representation.ofModule (k := ℂ) (G := H) S
  let hS := Module.Finite.of_injective u.toLinearMap hu
  let := hS
  have hSsm := isSmoothFiniteRepresentation_of_injective_intertwining
    (inferInstance : Module.Finite ℂ τ) hS r r' hrs u.toLinearMap hu (u.isIntertwining _ _)
  let v : FDRep ℂ H := FDRep.of r'
  have hvsm : IsSmoothFiniteRepresentation (I := J) inferInstance v.ρ := hSsm
  have hlevelr : HasRepresentationLevelAtMost inferInstance r hrs Z' 2 :=
    hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance τ.ρ hs
      (Subgroup.inclusion hHK) hinc id γ β hγ hβ hγ₀ hβ₀ he 2 hlevel
  have hlevelv : HasRepresentationLevelAtMost inferInstance v.ρ hvsm Z' 2 :=
    hasRepresentationLevelAtMost_of_injective_intertwining H inferInstance hS hrs hSsm
      u hu Z' 2 hlevelr
  let fu := sphericalCompactMultiplicityRestriction A K H hHK u f
  obtain ⟨lv, hlv⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ H) _ fu hfu
  have hpv : compactTypeMk v hvsm hir ∈ petiteCompactTypes A H Z' tr[H] :=
    (compactTypeMk_mem_petiteCompactTypes_iff A H Z' tr[H] v hvsm hir).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z' 2 v hvsm hir).mpr hlevelv, lv, hlv⟩
  let : IsIrreducible sph[H, v.ρ] := hind v hvsm hir hpv
  have hu₀ : u ≠ 0 := by
    intro hzero
    apply hfu
    ext z
    change f (u z) = 0
    simp [hzero]
  exact ⟨v, hvsm, hir, hpv,
    ⟨sphericalCompactMultiplicityRestrictionEquiv A K H hHK hprod u hu₀⟩⟩

end Langlands.RealCoveringGroups
