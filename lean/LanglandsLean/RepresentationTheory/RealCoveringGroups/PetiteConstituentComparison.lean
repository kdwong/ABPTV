import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetitePositivityTransfer

/-!
# Equality of the original petite Weyl constituent sets

Home entry: `unitary_shimura.petite_positivity_transfer`.
The Weyl quotients are identified by their specified group isomorphism.
The existing `weylTypeEquivOfMulEquiv` transports their irreducible classes.
The conclusion expands equality of the existing `petiteWeylConstituents`
sets into occurrence of actual contravariant multiplicity representations.
-/

noncomputable section

open Representation CategoryTheory
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
