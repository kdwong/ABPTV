import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetitePositivityTransfer

/-!
# Proposition 13.21 on the original compact multiplicity spaces

Home entry: `unitary_shimura.petite_positivity_transfer`.
Both compact families are precisely the families of Definition 10.7, expressed
on finite-dimensional representatives. Their multiplicities are the existing
`CompactMultiplicity`, with the existing compact-normalizer quotient actions.
The hypothesis on their constituent sets is the original equality of sets of
irreducible Weyl classes, transported by the specified Weyl group isomorphism.

The two applications of Corollary 13.19 are explicit: the covering side uses
`compact_petite_intertwiner_product`; the linear side uses
`linear_petite_intertwiner_product`. The petite level conditions are deduced
from membership in the original compact family. All simple-factor identities
are supplied by those proved theorems. The accepted assumptions are Theorem
13.10 and the standard-intertwiner factorization (13.12). Continuity specifies
common ordinary representatives and includes removable values.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## Equality of the original petite Weyl constituent sets

The Weyl quotients are identified by their specified group isomorphism.
The existing `weylTypeEquivOfMulEquiv` transports their irreducible classes.
The conclusion expands equality of the existing `petiteWeylConstituents`
sets into occurrence of actual contravariant multiplicity representations.
-/

section

open Representation CategoryTheory
open scoped Manifold ContDiff

set_option quotPrecheck false

variable {G G' F F' E H E' H' ι : Type*} [Group G] [Group G']
  [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
  (A K : Subgroup G) (A' K' : Subgroup G')
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace K] {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace K'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' K']
  [LieGroup I' ∞ K'] [CompactSpace K']

local notation "W" =>
  ↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)
local notation "W'" =>
  ↥(K' ⊓ Subgroup.normalizer A') ⧸ A'.subgroupOf (K' ⊓ Subgroup.normalizer A')
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iM'" => Subgroup.inclusion (inf_le_right : A' ⊓ K' ≤ K')

local instance (μ : FDRep ℂ K) : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K') : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K') : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Equality of the original sets in Definition 10.7 gives exactly the
irreducible-occurrence hypothesis used in Proposition 13.21.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem petiteWeylConstituents_eq_imp_occurrence_iff
    (Z : ι → GroupLieAlgebra I K) (Z' : ι → GroupLieAlgebra I' K')
    (μ₀ : Representation ℂ K F) (μ₀' : Representation ℂ K' F')
    (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
    (hC : ∀ μ, μ ∈ C ↔ ∃ hs hi,
      compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z (μ₀.comp iM))
    (hC' : ∀ μ, μ ∈ C' ↔ ∃ hs hi,
      compactTypeMk μ hs hi ∈ petiteCompactTypes A' K' Z' (μ₀'.comp iM'))
    (q : W ≃* W')
    (hSigma : (weylTypeEquivOfMulEquiv q) ''
      petiteWeylConstituents A' K' Z' (μ₀'.comp iM') rfl =
        petiteWeylConstituents A K Z (μ₀.comp iM) rfl)
    (π : FDRep ℂ W) (hπ : IsIrreducible π.ρ) :
    (∃ μ : C, ∃ f : IntertwiningMap π.ρ
      (compactMultiplicityRepresentation (μ := μ.val.ρ) (μ₀ := μ₀) rfl),
        Function.Injective f) ↔
    (∃ μ : C', ∃ f : IntertwiningMap π.ρ
      ((compactMultiplicityRepresentation (μ := μ.val.ρ) (μ₀ := μ₀') rfl).comp
        q.toMonoidHom), Function.Injective f) := by
  let π' := FDRep.of (π.ρ.comp q.symm.toMonoidHom)
  have hπ' : IsIrreducible π'.ρ :=
    (irreducible_comp_surjective_iff q.symm.toMonoidHom q.symm.surjective π.ρ).mpr hπ
  have hclass : (weylTypeEquivOfMulEquiv q).symm (weylTypeMk A K π hπ) =
      weylTypeMk A' K' π' hπ' := rfl
  have hmem : weylTypeMk A K π hπ ∈ petiteWeylConstituents A K Z (μ₀.comp iM) rfl ↔
      weylTypeMk A' K' π' hπ' ∈
        petiteWeylConstituents A' K' Z' (μ₀'.comp iM') rfl := by
    rw [← hSigma, ← hclass]
    constructor
    · rintro ⟨t, ht, he⟩
      have hh : (weylTypeEquivOfMulEquiv q).symm (weylTypeMk A K π hπ) = t := by
        rw [← he, Equiv.symm_apply_apply]
      rwa [hh]
    · intro ht
      exact ⟨_, ht, (weylTypeEquivOfMulEquiv q).apply_symm_apply _⟩
  rw [petiteWeylConstituents_occurrence_iff A K Z (μ₀.comp iM) rfl C hC π hπ,
    petiteWeylConstituents_occurrence_iff A' K' Z' (μ₀'.comp iM') rfl C' hC' π' hπ'] at hmem
  constructor
  · rintro ⟨μ, f, hf⟩
    obtain ⟨υ, hυ, g, hg⟩ := hmem.mp ⟨μ.val, μ.property, f, hf⟩
    refine ⟨⟨υ, hυ⟩, ⟨g.toLinearMap, ?_⟩, hg⟩
    intro w
    apply LinearMap.ext
    intro v
    change g (π.ρ w v) =
      compactMultiplicityRepresentation (μ := υ.ρ) (μ₀ := μ₀') rfl (q w) (g v)
    have he := g.isIntertwining _ _ (q w) v
    change g (π.ρ (q.symm (q w)) v) = _ at he
    simpa only [q.symm_apply_apply] using he
  · rintro ⟨υ, g, hg⟩
    have hg' : ∃ f : IntertwiningMap π'.ρ
        (compactMultiplicityRepresentation (μ := υ.val.ρ) (μ₀ := μ₀') rfl),
        Function.Injective f := by
      refine ⟨⟨g.toLinearMap, ?_⟩, hg⟩
      intro w
      apply LinearMap.ext
      intro v
      change g (π.ρ (q.symm w) v) =
        compactMultiplicityRepresentation (μ := υ.val.ρ) (μ₀ := μ₀') rfl w (g v)
      have he := g.isIntertwining _ _ (q.symm w) v
      change g (π.ρ (q.symm w) v) =
        compactMultiplicityRepresentation (μ := υ.val.ρ) (μ₀ := μ₀') rfl
          (q (q.symm w)) (g v) at he
      simpa only [q.apply_symm_apply] using he
    obtain ⟨μ, hμ, f, hf⟩ := hmem.mpr ⟨υ.val, υ.property, hg'.choose, hg'.choose_spec⟩
    exact ⟨⟨μ, hμ⟩, f, hf⟩

end

open Representation CategoryTheory Set
open scoped Manifold ContDiff Topology

set_option quotPrecheck false

variable {G G' E H E' H' ι X Y U V J J' : Type*} {F₀ F₀' : Type} [Group G] [Group G']
  [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [NormedSpace ℝ F₀]
  [IsScalarTower ℝ ℂ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup F₀'] [NormedSpace ℂ F₀'] [NormedSpace ℝ F₀']
  [IsScalarTower ℝ ℂ F₀'] [CompleteSpace F₀']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup J] [Module ℂ J] [Module ℝ J] [IsScalarTower ℝ ℂ J]
  [AddCommGroup J'] [Module ℂ J'] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
  (A K : Subgroup G) (A' K' : Subgroup G')
  [TopologicalSpace K] {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  [LieGroup I ∞ K] [CompactSpace K]
  [TopologicalSpace K'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' K']
  [LieGroup I' ∞ K'] [CompactSpace K']

local notation "W" =>
  ↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)
local notation "W'" =>
  ↥(K' ⊓ Subgroup.normalizer A') ⧸ A'.subgroupOf (K' ⊓ Subgroup.normalizer A')
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iM'" => Subgroup.inclusion (inf_le_right : A' ⊓ K' ≤ K')
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
local notation "iN'" => Subgroup.inclusion (inf_le_left : K' ⊓ Subgroup.normalizer A' ≤ K')

local instance (μ : FDRep ℂ K) : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K') : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
local instance (μ : FDRep ℂ K') : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

variable (μ₀ : Representation ℂ K F₀) (μ₀' : Representation ℂ K' F₀')
  (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))

local notation "M" => (fun μ : C ↦ CompactMultiplicity A K (μ₀.comp iM) μ.val.ρ)
local notation "M'" => (fun μ : C' ↦ CompactMultiplicity A' K' (μ₀'.comp iM') μ.val.ρ)
local notation "ρ" =>
  (fun μ : C ↦ compactMultiplicityRepresentation (μ := μ.val.ρ) (μ₀ := μ₀) rfl)
local notation "ρ'" =>
  (fun μ : C' ↦ compactMultiplicityRepresentation (μ := μ.val.ρ) (μ₀ := μ₀') rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Proposition 13.21 in its original compact and Weyl categories, assuming
Theorem 13.10 and the accepted factorization theorem (13.12). The equality of
constituent sets is the original hypothesis of Definition 10.7. The proof
invokes both cases of the already formalized Corollary 13.19.

Blueprint: unitary_shimura.petite_positivity_transfer
-/
theorem original_petite_positivity_transfer [Finite W]
    (P : RootPairing ι ℚ X Y) (Q : RootPairing ι ℚ U V)
    (hF₀ : Module.Finite ℂ F₀)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF₀ μ₀)
    (hF₀' : Module.Finite ℂ F₀')
    (hμ₀' : IsSmoothFiniteRepresentation (I := I') hF₀' μ₀')
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h4 : ∀ i, r i (4 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hF₀ μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ι → ℝ) (τ : ι → ℚ)
    (hscale : ∀ (i : ι) (z : ℂ), z / ((1 - κ i : ℝ) : ℂ) = (τ i : ℂ) * z)
    (hTwo : ∀ i, (κ i = 0 ∧ r i (2 * Real.pi) = 1) ∨
      (κ i = 1 / 2 ∧ ∀ w : F₀, μ₀ (r i (2 * Real.pi)) w = -w))
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (r' : ι → ℝ → K') (hr' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (r' i))
    (h0' : ∀ i, r' i 0 = 1) (hadd' : ∀ i s t, r' i (s + t) = r' i s * r' i t)
    (h2' : ∀ i, r' i (2 * Real.pi) = 1) (hπ' : ∀ i, (r' i Real.pi : G') ∈ A')
    (hlevel₀' : ∀ i z, (imaginaryFiniteRepresentationDifferential hF₀' μ₀' hμ₀'
      (rootCompactGenerator (I := I') (r' i) (h0' i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n' : ι → ↥(K' ⊓ Subgroup.normalizer A'))
    (hn' : ∀ i, iN' (n' i) = r' i (Real.pi / 2))
    (hC : ∀ μ, μ ∈ C ↔ ∃ hs hi, compactTypeMk μ hs hi ∈ petiteCompactTypes A K
      (fun i ↦ rootCompactGenerator (I := I) (r i) (h0 i)) (μ₀.comp iM))
    (hC' : ∀ μ, μ ∈ C' ↔ ∃ hs hi, compactTypeMk μ hs hi ∈ petiteCompactTypes A' K'
      (fun i ↦ rootCompactGenerator (I := I') (r' i) (h0' i)) (μ₀'.comp iM'))
    (q : W ≃* W') (hlabels : ∀ i, q (QuotientGroup.mk (n i)) = QuotientGroup.mk (n' i))
    (hSigma : (weylTypeEquivOfMulEquiv q) '' petiteWeylConstituents A' K'
      (fun i ↦ rootCompactGenerator (I := I') (r' i) (h0' i)) (μ₀'.comp iM') rfl =
        petiteWeylConstituents A K
          (fun i ↦ rootCompactGenerator (I := I) (r i) (h0 i)) (μ₀.comp iM) rfl)
    (D : V →ₗ[ℚ] Y) (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (S : ∀ μ : C, ι → ℂ → Module.End ℂ (M μ))
    (S' : ∀ μ : C', ι → ℂ → Module.End ℂ (M' μ))
    (hmer : ∀ μ i φ v, MeromorphicOn (fun z ↦ (S μ i z φ) v) univ)
    (hmer' : ∀ μ i φ v, MeromorphicOn (fun z ↦ (S' μ i z φ) v) univ)
    (hreal : ∀ μ i (s : ℝ), 0 < s → ∀ φ v, (S μ i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ.val.ρ μ₀ (κ i) s φ.toLinearMap v)
    (hreal' : ∀ μ i (s : ℝ), 0 < s → ∀ φ v, (S' μ i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r' i) μ.val.ρ μ₀' 0 s φ.toLinearMap v)
    (hcont : ∀ μ i z, 1 + (τ i : ℂ) * z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S μ i t φ) v) z)
    (hcont' : ∀ μ i z, 1 + z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S' μ i t φ) v) z)
    (word : List ι)
    (T : ∀ μ : C, (Y →ₗ[ℚ] ℂ) → Module.End ℂ (M μ))
    (T' : ∀ μ : C', (V →ₗ[ℚ] ℂ) → Module.End ℂ (M' μ))
    (hfactor : ∀ μ η, WeylWordRegular P τ word η →
      T μ η = intertwinerWordOperator P (S μ) word η)
    (hfactor' : ∀ μ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = intertwinerWordOperator Q (S' μ) word η)
    (ν : Y →ₗ[ℚ] ℂ)
    (hc : ∀ μ x (l : M μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T μ (t • ν) x)) 1)
    (hc' : ∀ μ x (l : M' μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' μ (t • (ν.comp D)) x)) 1)
    (c : ∀ μ : C, InnerProductSpace.Core ℂ (M μ))
    (c' : ∀ μ : C', InnerProductSpace.Core ℂ (M' μ))
    (π : Representation ℂ K J) (π' : Representation ℂ K' J')
    (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (b' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (h13_10 : (∀ μ x y, (c μ).inner (T μ ν x) y = (c μ).inner x (T μ ν y)) ∧
      (IsNonnegativeOnCompactFamily C π b ↔
        ∀ μ x, 0 ≤ ((c μ).inner x (T μ ν x)).re))
    (h13_10' : (∀ μ x y, (c' μ).inner (T' μ (ν.comp D) x) y =
        (c' μ).inner x (T' μ (ν.comp D) y)) ∧
      (IsNonnegativeOnCompactFamily C' π' b' ↔
        ∀ μ x, 0 ≤ ((c' μ).inner x (T' μ (ν.comp D) x)).re)) :
    IsNonnegativeOnCompactFamily C π b ↔ IsNonnegativeOnCompactFamily C' π' b' := by
  let : Module.Finite ℂ F₀ := hF₀
  let : Module.Finite ℂ F₀' := hF₀'
  have h19 (μ : C) : ∀ η, WeylWordRegular P τ word η →
      T μ η = weylWordOperator P (ρ μ) (fun i ↦ QuotientGroup.mk (n i)) τ word η := by
    obtain ⟨hs, hi, hμ⟩ := (hC μ.val).mp μ.property
    have hl := ((compactTypeMk_mem_petiteCompactTypes_iff A K _ _ μ.val hs hi).mp hμ).1
    have hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential
        (inferInstance : Module.Finite ℂ μ.val) μ.val.ρ hs
          (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2 := by
      have hh := (hasCompactTypeLevelAtMost_mk _ 2 μ.val hs hi).mp hl
      exact hh.2
    exact compact_petite_intertwiner_product A K μ.val.ρ μ₀ P inferInstance hs hF₀ hμ₀
      r hr h0 hadd h4 hπ hlevel hlevel₀ κ τ hscale hTwo n hn
      (S μ) (hmer μ) (hreal μ) (hcont μ) word (T μ) (hfactor μ)
  have h19' (μ : C') : ∀ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = weylWordOperator Q ((ρ' μ).comp q.toMonoidHom)
        (fun i ↦ QuotientGroup.mk (n i)) (fun _ ↦ 1) word η := by
    obtain ⟨hs, hi, hμ⟩ := (hC' μ.val).mp μ.property
    have hl := ((compactTypeMk_mem_petiteCompactTypes_iff A' K' _ _ μ.val hs hi).mp hμ).1
    have hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential
        (inferInstance : Module.Finite ℂ μ.val) μ.val.ρ hs
          (rootCompactGenerator (I := I') (r' i) (h0' i))).HasEigenvalue z → ‖z‖ ≤ 2 := by
      have hh := (hasCompactTypeLevelAtMost_mk _ 2 μ.val hs hi).mp hl
      exact hh.2
    intro η hη
    have he := linear_petite_intertwiner_product A' K' μ.val.ρ μ₀' Q inferInstance hs
      hF₀' hμ₀' r' hr' h0' hadd' h2' hπ' hlevel hlevel₀' n' hn'
      (S' μ) (hmer' μ) (hreal' μ) (hcont' μ) word (T' μ) (hfactor' μ) η hη
    rw [weylWordOperator_representation_comp]
    have hlabel' : (fun i ↦ q.toMonoidHom (QuotientGroup.mk (n i))) =
        (fun i ↦ QuotientGroup.mk (n' i)) := funext hlabels
    rw [hlabel']
    exact he
  exact petite_positivity_transfer C C' π π' b b'
    (fun μ : C ↦ M μ) (fun μ : C' ↦ M' μ)
    (fun μ ↦ ρ μ) (fun μ ↦ (ρ' μ).comp q.toMonoidHom) c c' T T'
    P Q (fun i ↦ QuotientGroup.mk (n i)) τ D hcoroot hreflection word ν
    h19 h19' hc hc' h13_10 h13_10'
    (petiteWeylConstituents_eq_imp_occurrence_iff A K A' K' _ _ μ₀ μ₀' C C' hC hC' q hSigma)

end Langlands.RealCoveringGroups
