import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import Mathlib.RepresentationTheory.Maschke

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


variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]

variable (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) (w : W[A,K] ≃* P.weylGroup)

variable {EK HK J F : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [AddCommGroup F] [Module ℂ F]
  (Z : J → GroupLieAlgebra IK K) (δ : Representation ℂ ↥(A ⊓ K) F)
  {μ₀ : Representation ℂ K F} (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

private local instance (V : FDRep ℂ K) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ K) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- A membership criterion on each irreducible representative gives equality
of the two sets of classes. -/
theorem petiteWeylConstituents_eq_of_iff
    (h : ∀ (σ : FDRep ℂ W[A,K]) (hσ : Representation.IsIrreducible σ.ρ),
      weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
        IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom)) :
    petiteWeylConstituents A K Z δ hδ = petiteIrreducibleWeylTypes A K P b w := by
  ext s
  constructor
  · rintro ⟨μ, hs, hi, hp, σ, hσ, rfl, f, hf⟩
    exact ⟨⟨⟨σ, hσ⟩, (h σ hσ).mp ⟨μ, hs, hi, hp, σ, hσ, rfl, f, hf⟩⟩, rfl⟩
  · rintro ⟨⟨⟨σ, hσ⟩, hp⟩, rfl⟩
    exact (h σ hσ).mpr hp


end Langlands.RealCoveringGroups
