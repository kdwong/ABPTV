import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentPetiteRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentPetiteCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # The spherical petite classification and compact components -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) compactComponentSphericalRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) compactComponentSphericalScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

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
