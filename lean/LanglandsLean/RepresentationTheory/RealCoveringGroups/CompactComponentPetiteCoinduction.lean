import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactComponentCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants

/-! # Spherical petite multiplicities realized by compact coinduction -/

noncomputable section

open Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
