import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import Mathlib.RepresentationTheory.Maschke
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanMultiplicityContainment

/-! # Petite Weyl classes and occurrence in contravariant multiplicities -/

noncomputable section

open CategoryTheory Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 12000
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))

variable {G : Type*} [Group G] (A K : Subgroup G)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)

variable {EK HK J F : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [AddCommGroup F] [Module ℂ F]
  (Z : J → GroupLieAlgebra IK K) (δ : Representation ℂ ↥(A ⊓ K) F)
  {μ₀ : Representation ℂ K F} (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

private local instance (V : FDRep ℂ K) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ K) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- An occurrence test using the nonzero contravariant multiplicity, in place
of a separate Cartan embedding. The equivalence uses Maschke's theorem. -/
theorem weylTypeMk_mem_petiteWeylConstituents_iff_of_finite [Finite ↥(A ⊓ K)] [Representation.IsIrreducible δ]
    (σ : FDRep ℂ W[A,K]) (hσ : Representation.IsIrreducible σ.ρ) :
    weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
      ∃ (μ : FDRep ℂ K)
        (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        Representation.IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hs Z 2 ∧
        ∃ f : IntertwiningMap σ.ρ (compactMultiplicityRepresentation (μ := μ.ρ) hδ),
          Function.Injective f := by
  let := hσ
  have hmem := weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ σ hσ
  constructor
  · intro h
    obtain ⟨μ, hs, hi, hm, f, hf⟩ := hmem.mp h
    have hp := ((compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hs hi).mp hm).1
    exact ⟨μ, hs, hi, (hasCompactTypeLevelAtMost_mk Z 2 μ hs hi).mp hp, f, hf⟩
  · rintro ⟨μ, hs, hi, hp, f, hf⟩
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ W[A,K]) (Representation.asModule σ.ρ)
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    have hnontrivial : Nontrivial (CompactMultiplicity A K δ μ.ρ) :=
      hf.nontrivial (f := f)
    have h := (nontrivial_compactMultiplicity_iff_contains A K (δ := δ) (μ := μ.ρ)).mp hnontrivial
    exact hmem.mpr ⟨μ, hs, hi, (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hs hi).mpr
      ⟨(hasCompactTypeLevelAtMost_mk Z 2 μ hs hi).mpr hp, h⟩, f, hf⟩


end Langlands.RealCoveringGroups
