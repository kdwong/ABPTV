import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactComponentCoinduction
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # The spherical petite classification and compact components -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold MonoidAlgebra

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

end

section

open scoped ContDiff Manifold MonoidAlgebra

local instance (priority := 25) componentPetiteCoinductionRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) componentPetiteCoinductionScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable {G E X ι : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  (A K H : Subgroup G)
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K] [T2Space K]
  [Fintype ↥(A ⊓ K)] [Fact (IsOpen (H.subgroupOf K : Set K))] [(H.subgroupOf K).Normal]

attribute [local instance] openSubgroupChartedSpace

local notation "S" => H.subgroupOf K
set_option quotPrecheck false in
local notation "tr[" L "]" => Representation.trivial ℂ ↥(A ⊓ L) ℂ
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)
set_option quotPrecheck false in
local notation "W[" L "]" => ↥(L ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (L ⊓ Subgroup.normalizer A)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A smooth inducing type whose spherical multiplicity is irreducible
is realized, with its entire spherical multiplicity and level bound,
by an irreducible summand of compact coinduction.

Blueprint: unitary_shimura.smooth_compact_component_coinduction
-/
theorem exists_sphericalPetiteCoinduced_summand_of_irreducible
    (hHK : H ≤ K)
    (hprod : ∀ k : K, ∃ m : ↥(A ⊓ K), ∃ h : H, (m : G) * (h : G) = (k : G))
    (η : ι → ℝ → S) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η i)) (hη₀ : ∀ i, η i 0 = 1)
    (hconj : ∀ (m : ↥(A ⊓ K)) i,
      let g : K := ⟨m.val, m.property.2⟩
      (∀ t, g * (η i t : K) * g⁻¹ = (η i t : K)) ∨
      (∀ t, g * (η i t : K) * g⁻¹ = (η i (-t) : K)))
    (σ : FDRep ℂ H)
    (hσ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ σ)
      (σ.ρ.comp (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom))
    (hbound : HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ σ) _ hσ
      (fun i ↦ rootCompactGenerator (I := I) (η i) (hη₀ i)) 2)
    [IsIrreducible sph[H, σ.ρ]] :
    let Z := fun i ↦ rootCompactGenerator (I := I) (fun t ↦ (η i t : K))
      (congrArg Subtype.val (hη₀ i))
    ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hi : IsIrreducible τ.ρ), compactTypeMk τ hτ hi ∈ petiteCompactTypes A K Z tr[K] ∧
      Nonempty (Representation.Equiv
        ((sph[K, τ.ρ]).comp (compactComponentNormalizerQuotientEquiv A K H hHK hprod).toMonoidHom)
        sph[H, σ.ρ]) := by
  classical
  intro Z
  let V := coindV (Subgroup.inclusion hHK) σ.ρ
  let π : Representation ℂ K V := coind (Subgroup.inclusion hHK) σ.ρ
  let hV : Module.Finite ℂ V := finiteDimensional_coind_of_compact_factorization A K H hHK σ.ρ hprod
  let hπ := isSmoothFiniteRepresentation_coind_of_open_normal A K H hHK σ.ρ hprod
    (inferInstance : Module.Finite ℂ σ) hV hσ
  have hlevel : HasRepresentationLevelAtMost hV π hπ Z 2 :=
    hasRepresentationLevelAtMost_coind_of_signed_rotations A K H hHK σ.ρ hprod _ hV
      hσ hπ η hη hη₀ hconj 2 hbound
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let : IsSemisimpleRepresentation π := isSemisimpleRepresentation_of_smoothFinite hV π hπ
  let q := compactComponentNormalizerQuotientEquiv A K H hHK hprod
  have e : Representation.Equiv ((sph[K, π]).comp q.toMonoidHom) sph[H, σ.ρ] :=
    sphericalCompactMultiplicityCoindEquiv A K H hHK σ.ρ hprod
  obtain ⟨P, hP, hU, hρ, hl, ⟨s⟩⟩ := exists_smooth_bounded_sphericalMultiplicity_summand_of_pullback
    A K π hV hπ Z 2 hlevel q.toMonoidHom q.surjective sph[H, σ.ρ] e
  let ρ := Representation.ofModule (k := ℂ) (G := K) P
  let := hU
  let c := (Module.finBasis ℂ (RestrictScalars ℂ ℂ[K] P)).equivFun
  let ρ' := c.conjRingEquiv.toMonoidHom.comp ρ
  let eρ : Representation.Equiv ρ ρ' := Representation.Equiv.mk c (fun k ↦ by
    apply LinearMap.ext
    intro v
    change c (ρ k v) = c (ρ k (c.symm (c v)))
    rw [c.symm_apply_apply])
  let τ : FDRep ℂ K := FDRep.of ρ'
  have hi : IsIrreducible τ.ρ := by
    let := hP
    exact irreducible_of_representationEquiv eρ.symm
  have hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ :=
    isSmoothFiniteRepresentation_of_injective_intertwining hU inferInstance ρ τ.ρ hρ
      eρ.symm.toLinearEquiv.toLinearMap eρ.symm.injective
      (eρ.symm.toIntertwiningMap.isIntertwining _ _)
  have hl' : HasRepresentationLevelAtMost inferInstance τ.ρ hs Z 2 :=
    (hasRepresentationLevelAtMost_iff_of_equiv hU inferInstance ρ τ.ρ hρ hs eρ Z 2).mp hl
  let ep := compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) eρ.symm
  let eq : Representation.Equiv ((sph[K, τ.ρ]).comp q.toMonoidHom)
      ((sph[K, ρ]).comp q.toMonoidHom) :=
    Representation.Equiv.mk ep.toLinearEquiv (fun x ↦ ep.isIntertwining' (q x))
  let es := eq.trans s
  let : Nontrivial (CompactMultiplicity A H tr[H] σ.ρ) :=
    IsSimpleModule.nontrivial ℂ[W[H]] (sph[H, σ.ρ]).asModule
  let : Nontrivial (CompactMultiplicity A K tr[K] τ.ρ) := es.symm.injective.nontrivial
  obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity A K tr[K] τ.ρ)
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) _ f hf
  exact ⟨τ, hs, hi, (compactTypeMk_mem_petiteCompactTypes_iff A K Z tr[K] τ hs hi).mpr
    ⟨(hasCompactTypeLevelAtMost_mk Z 2 τ hs hi).mpr hl', j, hj⟩, ⟨es⟩⟩

end

open scoped ContDiff Manifold

attribute [local instance 25] complexModuleReal complexModuleScalarTower

variable {G E X E' X' ι Rts U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X'] {J : ModelWithCorners ℝ E' X'}
  [Fintype Rts] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K H : Subgroup G)
  [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K] [T2Space K]
  [TopologicalSpace H] [ChartedSpace X' H] [LieGroup J ∞ H] [CompactSpace H] [T2Space H]
  [Finite ↥(A ⊓ K)] [Finite ↥(A ⊓ H)]
  [Fact (IsOpen (H.subgroupOf K : Set K))] [(H.subgroupOf K).Normal]

attribute [local instance] openSubgroupChartedSpace

local notation "S" => H.subgroupOf K
set_option quotPrecheck false in
local notation "W[" L "]" => ↥(L ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (L ⊓ Subgroup.normalizer A)
set_option quotPrecheck false in
local notation "tr[" L "]" => Representation.trivial ℂ ↥(A ⊓ L) ℂ
local notation "sph[" L "," r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The two spherical petite assertions pass from an open normal compact
subgroup to the full compact group when the compact Cartan meets all
components and its conjugation preserves the prescribed curves up to sign.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalPetite_iff_and_individual_of_compact_components
    (hHK : H ≤ K) (hinc : ContMDiff J I ∞ (Subgroup.inclusion hHK))
    (hu : ContMDiff I J ∞ (Subgroup.subgroupOfEquivOfLe hHK : S → H))
    (hprod : ∀ k : K, ∃ m : ↥(A ⊓ K), ∃ h : H, (m : G) * (h : G) = (k : G))
    (η : ι → ℝ → S) (hη : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η i)) (hη₀ : ∀ i, η i 0 = 1)
    (hconj : ∀ (m : ↥(A ⊓ K)) i,
      let g : K := ⟨m.val, m.property.2⟩
      (∀ t, g * (η i t : K) * g⁻¹ = (η i t : K)) ∨
      (∀ t, g * (η i t : K) * g⁻¹ = (η i (-t) : K)))
    (w : W[H] ≃* P.weylGroup) :
    let β := fun i t ↦ Subgroup.subgroupOfEquivOfLe hHK (η i t)
    let β₀ : ∀ i, β i 0 = 1 := fun i ↦ (congrArg _ (hη₀ i)).trans (map_one _)
    let Z' := fun i ↦ rootCompactGenerator (I := J) (β i) (β₀ i)
    let Z := fun i ↦ rootCompactGenerator (I := I) (fun t ↦ (η i t : K))
      (congrArg Subtype.val (hη₀ i))
    let wK := (compactComponentNormalizerQuotientEquiv A K H hHK hprod).symm.trans w
    SphericalPetiteClassification P b A H Z' w →
    SphericalPetiteClassification P b A K Z wK := by
  intro β β₀ Z' Z wK hclass
  obtain ⟨hc, hi⟩ := hclass
  let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  let u : S →* H := (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom
  let γ (i : ι) (t : ℝ) : K := η i t
  have hγ₀ (i : ι) : γ i 0 = 1 := congrArg Subtype.val (hη₀ i)
  have hβ (i : ι) : ContMDiff 𝓘(ℝ, ℝ) J ∞ (β i) := hu.comp (hη i)
  have hγ (i : ι) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := hinc.comp (hβ i)
  let q := compactComponentNormalizerQuotientEquiv A K H hHK hprod
  have hforward :=
    exists_sphericalPetiteRestriction_equiv_of_irreducible A K H hHK hinc hprod γ β hγ hβ
      hγ₀ β₀ (fun _ _ ↦ rfl) (fun υ hs hr hp ↦ (hi υ hs hr hp).1)
  refine sphericalPetite_iff_and_individual_of_multiplicityEquivalences
    P b A K A H Z Z' q w ⟨hc, hi⟩ hforward ?_
  intro υ hs hr hp
  let : Representation.IsIrreducible sph[H, υ.ρ] := (hi υ hs hr hp).1
  have hl := (compactTypeMk_mem_petiteCompactTypes_iff A H Z' tr[H] υ hs hr).mp hp
  have hl' := (hasCompactTypeLevelAtMost_mk Z' 2 υ hs hr).mp hl.1
  have hlevel :=
    hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance υ.ρ hs u hu id
      β η hβ hη β₀ hη₀ (fun _ _ ↦ rfl) 2 hl'
  exact exists_sphericalPetiteCoinduced_summand_of_irreducible A K H hHK hprod η hη hη₀
    hconj υ (hs.comp u hu) hlevel

end Langlands.RealCoveringGroups
