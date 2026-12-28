import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.InducingMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence

/-! # Independence of the compact charts under smooth identification -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G E E' H H' J F : Type*} [Group G] (A K : Subgroup G)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace K] [ChartedSpace H K] [ChartedSpace H' K]
  [LieGroup I ∞ K] [LieGroup I' ∞ K] [CompactSpace K]
  [AddCommGroup F] [Module ℂ F]

private local instance (V : FDRep ℂ K) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ K) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "M" => (A ⊓ K)

/-- An isomorphism of the compact inducing extensions preserves the set
of petite Weyl constituents for the induced isomorphism of Cartan types. -/
theorem petiteWeylConstituents_eq_of_inducing_equiv
    {F' : Type*} [AddCommGroup F'] [Module ℂ F']
    (Z : J → GroupLieAlgebra I K) {δ : Representation ℂ ↥(A ⊓ K) F}
    {δ' : Representation ℂ ↥(A ⊓ K) F'}
    {μ₀ : Representation ℂ K F} {τ₀ : Representation ℂ K F'}
    (hδ : μ₀.comp iM = δ) (hδ' : τ₀.comp iM = δ') (e : μ₀.Equiv τ₀) :
    petiteWeylConstituents A K Z δ hδ = petiteWeylConstituents A K Z δ' hδ' := by
  let eM : δ.Equiv δ' := by
    rw [← hδ, ← hδ']
    exact Representation.Equiv.mk e.toLinearEquiv (fun m ↦ e.isIntertwining' (iM m))
  ext s
  constructor
  · rintro ⟨μ, hs, hi, hp, σ, hσ, h, f, hf⟩
    obtain ⟨hl, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hs hi).mp hp
    have hp' := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ' μ hs hi).mpr
      ⟨hl, j.comp eM.symm.toIntertwiningMap, hj.comp eM.symm.injective⟩
    let E := compactMultiplicityRepresentationCongrInducing A K hδ hδ' (μ := μ.ρ) e
    exact ⟨μ, hs, hi, hp', σ, hσ, h, E.toIntertwiningMap.comp f, E.injective.comp hf⟩
  · rintro ⟨μ, hs, hi, hp, σ, hσ, h, f, hf⟩
    obtain ⟨hl, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ' μ hs hi).mp hp
    have hp' := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hs hi).mpr
      ⟨hl, j.comp eM.toIntertwiningMap, hj.comp eM.injective⟩
    let E := (compactMultiplicityRepresentationCongrInducing A K hδ hδ' (μ := μ.ρ) e).symm
    exact ⟨μ, hs, hi, hp', σ, hσ, h, E.toIntertwiningMap.comp f, E.injective.comp hf⟩

set_option backward.isDefEq.respectTransparency false in
private theorem petiteWeylConstituents_subset_of_smooth_identity
    (δ : Representation ℂ ↥M F)
    {μ₀ : Representation ℂ K F} (hδ : μ₀.comp iM = δ)
    (idSmooth : ContMDiff I' I ∞ (MonoidHom.id K))
    (γ η : J → ℝ → K) (h₀ : ∀ α, γ α 0 = 1) (h₀' : ∀ α, η α 0 = 1)
    (hr₁ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α))
    (hr₂ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (η α))
    (hRot : ∀ α, (∀ t, η α t = γ α t) ∨ ∀ t, η α t = γ α (-t)) :
    petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I) (γ α) (h₀ α)) δ hδ ⊆
      petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I') (η α) (h₀' α)) δ hδ := by
  rintro _ ⟨μ, hμ, hμi, hμp, σ, hσ, rfl, f, hf⟩
  let hμ' := hμ.comp (MonoidHom.id K) idSmooth
  have hlev := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance μ.ρ hμ (MonoidHom.id K) idSmooth id γ η hr₁ hr₂ h₀ h₀' hRot 2
  obtain ⟨hlev₀, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K _ δ μ hμ hμi).mp hμp
  have hlev₁ := (hasCompactTypeLevelAtMost_mk _ 2 μ hμ hμi).mp hlev₀
  have hlev₂ := (hasCompactTypeLevelAtMost_mk _ 2 μ hμ' hμi).mpr (hlev hlev₁)
  exact ⟨μ, hμ', hμi, (compactTypeMk_mem_petiteCompactTypes_iff A K _ δ μ hμ' hμi).mpr
    ⟨hlev₂, j, hj⟩, σ, hσ, rfl, f, hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Reversing any of the rotations and changing the compact charts by a
smooth identity in both directions preserves the Weyl constituent set. -/
theorem petiteWeylConstituents_eq_of_smooth_identity_of_signed_rotations
    (δ : Representation ℂ ↥M F)
    {μ₀ : Representation ℂ K F} (hδ : μ₀.comp iM = δ)
    (h : ContMDiff I I' ∞ (MonoidHom.id K))
    (h' : ContMDiff I' I ∞ (MonoidHom.id K))
    (γ η : J → ℝ → K) (h₀ : ∀ α, γ α 0 = 1) (h₀' : ∀ α, η α 0 = 1)
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α))
    (hs' : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (η α))
    (hRot : ∀ α, (∀ t, η α t = γ α t) ∨ ∀ t, η α t = γ α (-t)) :
    petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I) (γ α) (h₀ α)) δ hδ =
      petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I') (η α) (h₀' α)) δ hδ := by
  have hReverse (α : J) : (∀ t, γ α t = η α t) ∨ ∀ t, γ α t = η α (-t) := by
    rcases hRot α with hSame | hOpposite
    · exact Or.inl (fun t ↦ (hSame t).symm)
    · right
      intro t
      simpa only [neg_neg] using (hOpposite (-t)).symm
  exact Set.Subset.antisymm
    (petiteWeylConstituents_subset_of_smooth_identity A K δ hδ h' γ η h₀ h₀' hs hs' hRot)
    (petiteWeylConstituents_subset_of_smooth_identity A K δ hδ h η γ h₀' h₀ hs' hs hReverse)

set_option backward.isDefEq.respectTransparency false in
/-- Two smooth structures on the same compact subgroup give the same petite
Weyl constituents when the identity is smooth in both directions and the
specified rotations agree. -/
theorem petiteWeylConstituents_eq_of_smooth_identity
    (δ : Representation ℂ ↥M F)
    {μ₀ : Representation ℂ K F} (hδ : μ₀.comp iM = δ)
    (h : ContMDiff I I' ∞ (MonoidHom.id K))
    (h' : ContMDiff I' I ∞ (MonoidHom.id K))
    (γ : J → ℝ → K) (h₀ : ∀ α, γ α 0 = 1)
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α))
    (hs' : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ α)) :
    petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I) (γ α) (h₀ α)) δ hδ =
      petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I') (γ α) (h₀ α)) δ hδ := by
  exact petiteWeylConstituents_eq_of_smooth_identity_of_signed_rotations
    A K δ hδ h h' γ γ h₀ h₀ hs hs' (fun _ ↦ Or.inl (fun _ ↦ rfl))

end Langlands.RealCoveringGroups
