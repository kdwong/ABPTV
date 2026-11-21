import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # Both petite assertions for a compact component character -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 25) componentPetiteClassificationRealModule
    (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X

local instance (priority := 25) componentPetiteClassificationTower
    (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

variable {G E H ι Rts U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fintype Rts] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [CompactSpace K] (Z : ι → GroupLieAlgebra I K)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
set_option quotPrecheck false in
local notation "W" => ↥N ⧸ A.subgroupOf N

set_option maxHeartbeats 1800000 in
/-- The two petite assertions for a finite Cartan representation and
its compact extension, under the specified Weyl identification.

Blueprint: unitary_shimura.petite_type_sets
-/
def PetiteWeylClassification (w : W ≃* P.weylGroup)
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    {δ : Representation ℂ ↥(A ⊓ K) F} {μ₀ : Representation ℂ K F}
    (hδ : μ₀.comp iM = δ) : Prop :=
  (∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
    weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
      IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom)) ∧
  ∀ (τ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ),
    compactTypeMk τ hs hi ∈ petiteCompactTypes A K Z δ →
    let R := compactMultiplicityRepresentation (μ := τ.ρ) hδ
    Representation.IsIrreducible R ∧
      IsPetiteWeylRepresentation P b (R.comp w.symm.toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A compact character with open kernel transports both petite
assertions from the spherical case to its restriction to the
compact Cartan intersection.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem petiteWeylClassification_of_openKernel (w : W ≃* P.weylGroup)
    (χ : K →* ℂˣ) (hχ : IsOpen (χ.ker : Set K))
    (hclass : SphericalPetiteClassification P b A K Z w) :
    let δ := scalarCharacterTwist (χ.comp iM) (1 : Representation ℂ ↥(A ⊓ K) ℂ)
    let μ₀ := scalarCharacterTwist χ (1 : Representation ℂ K ℂ)
    let hδ : μ₀.comp iM = δ := rfl
    PetiteWeylClassification P b A K Z w hδ := by
  intro δ μ₀ hδ
  obtain ⟨hclasses, hindividual⟩ := hclass
  constructor
  · intro σ hσ
    rw [petiteWeylConstituents_eq_spherical_of_openKernel A K χ hχ Z]
    exact hclasses σ hσ
  · intro τ hs hi hp
    obtain ⟨υ, ht, hj, hp', ⟨e⟩⟩ :=
      exists_sphericalPetiteCompact_equiv_of_openKernel A K χ hχ Z τ hs hi hp
    obtain ⟨hi', hp'⟩ := hindividual υ ht hj hp'
    let := hi'
    exact ⟨irreducible_of_representationEquiv e,
      petiteWeyl_of_equiv_pullback P b e w.symm.toMonoidHom hp'⟩

end Langlands.RealCoveringGroups
