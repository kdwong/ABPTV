import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRankOnePetiteExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactTableExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteFamilyExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFourDetection

/-!
# Detection by the exhaustive classical compact families

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
Theorem 13.23 is the sole admitted detection result. The passage from
the full spherical petite family to each displayed family is proved.
-/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

local instance classicalDetectionRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance classicalDetectionScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

/-- The full spherical petite family for a compact group, its compact
Cartan normalizer, and the normalized compact root generators. Sphericity
means that the spherical normalizer multiplicity is nonzero. -/
def sphericalPetiteFDReps {E H K η : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K]
    [ChartedSpace H K] [LieGroup I ∞ K]
    (N : Subgroup K) (M : Subgroup N) (R : η → GroupLieAlgebra I K) :
    Set (FDRep ℂ K) :=
  {τ | ∃ (hs : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (_hi : Representation.IsIrreducible τ.ρ),
    HasRepresentationLevelAtMost inferInstance τ.ρ hs R 2 ∧
    Nontrivial (NormalizerMultiplicity M (τ.ρ.comp N.subtype)
      (Representation.trivial ℂ N ℂ))}

variable {J U W η : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {V L : Type*} [AddCommGroup V] [Module ℂ V] [LieRing L] [LieAlgebra ℝ L]

local notation "O[" T "]" => (Matrix.specialOrthogonalGroup T ℝ : Type _)
local notation "𝔬[" T "]" => (LieAlgebra.Orthogonal.so T ℝ).toSubmodule

section TypeD

local notation "K" => O[J] × O[J]
local notation "Iₖ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[J]) 𝓘(ℝ, ↥𝔬[J])
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "M" => (typeD_splitWeylAction (J := J)).ker

/-- Lemma 12.7: the exhaustive Table 4 family detects spherical unitarity,
assuming precisely the full-family assertion of Theorem 13.23.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem lemma12_7_proved_with_theorem13_23
    (e : Fin 2 ⊕ U ≃ J) (f : Fin 2 ⊕ W ≃ J)
    (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ a,
      R a = rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d) ∨
      R a = -rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeDCompactTableType τ.ρ} π B := by
  apply spherical_unitarizable_iff_nonnegative_on_compactFamily
    _ π σ hπ hirr hsph v hv B hB hpos
  intro h
  apply h13_23
  intro τ hτ
  obtain ⟨hτs, hτi, hlevel, hnonzero⟩ := hτ
  let := hτi
  let := hnonzero
  apply h τ
  exact typeD_compactTable_exhaustion_of_referenceRotationBounds τ hτs e f
    (fun d hd ↦ representationLevel_bound_of_generator_sign inferInstance τ.ρ hτs R 2
      hlevel _ (hR d hd))

end TypeD

section TypeB

local notation "J₀" => Unit ⊕ₗ J
local instance classicalDetectionPositiveOrder : LinearOrder J₀ :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))
local notation "K" => O[J₀] × O[J]
local notation "Iₖ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[J₀]) 𝓘(ℝ, ↥𝔬[J])
local notation "ed" => (Function.Embedding.inr : J ↪ J₀)
local notation "N" => orthogonalProductSplitNormalizer ed
local notation "M" => (orthogonalProductSplitWeylAction ed).ker

/-- Lemma 12.9: the exhaustive odd-orthogonal compact family detects
spherical unitarity, assuming Theorem 13.23 on the full petite family.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem lemma12_9_proved_with_theorem13_23
    (e a : Fin 2 ⊕ U ≃ J₀) (f : Fin 2 ⊕ W ≃ J)
    (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ b,
      R b = rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d) ∨
      R b = -rootCompactGenerator (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))
    (hshort : ∃ b, R b = rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a) ∨
      R b = -rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeBCompactTableType τ.ρ} π B := by
  apply spherical_unitarizable_iff_nonnegative_on_compactFamily
    _ π σ hπ hirr hsph v hv B hB hpos
  intro h
  apply h13_23
  intro τ hτ
  obtain ⟨hτs, hτi, hlevel, hnonzero⟩ := hτ
  let := hτi
  let := hnonzero
  apply h τ
  exact typeB_compactTable_exhaustion_of_referenceRotationBounds τ hτs e a f
    (hSpherical := hnonzero)
    (fun d hd ↦ representationLevel_bound_of_generator_sign inferInstance τ.ρ hτs R 2
      hlevel _ (hR d hd))
    (representationLevel_bound_of_generator_sign inferInstance τ.ρ hτs R 2
      hlevel _ hshort)

/-- The rank-one instance of Lemma 12.9, with the same admitted Theorem 13.23.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem lemma12_9_rankOne_proved_with_theorem13_23
    (hcard : Fintype.card J = 1) (a : Fin 2 ⊕ U ≃ J₀)
    (R : η → GroupLieAlgebra Iₖ K)
    (hshort : ∃ b, R b = rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a) ∨
      R b = -rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (sphericalPetiteFDReps («K» := K) (I := Iₖ) N M R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeBCompactTableType τ.ρ} π B := by
  apply spherical_unitarizable_iff_nonnegative_on_compactFamily
    _ π σ hπ hirr hsph v hv B hB hpos
  intro h
  apply h13_23
  intro τ hτ
  obtain ⟨hτs, hτi, hlevel, hnonzero⟩ := hτ
  let := hτi
  let := hnonzero
  apply h τ
  exact typeB_rankOne_compactTable_exhaustion hcard τ hτs a
    (hSpherical := hnonzero)
    (representationLevel_bound_of_generator_sign inferInstance τ.ρ hτs R 2
      hlevel _ hshort)

end TypeB

section TypeA

local notation "K" => O[J]
local notation "Iₖ" => 𝓘(ℝ, ↥𝔬[J])
local notation "A" => specialLinearDiagonalCartan J
local notation "Kₐ" => specialLinearOrthogonalSubgroup J
local notation "Nₐ" => Kₐ ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ))
local notation "Mₐ" => (A).subgroupOf Nₐ

/-- The full spherical petite family for the special-linear split Cartan,
written on its canonically isomorphic special orthogonal compact group. -/
def typeASphericalPetiteFDReps (R : η → GroupLieAlgebra Iₖ K) : Set (FDRep ℂ K) :=
  {τ | ∃ (hs : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ.ρ)
      (_hi : Representation.IsIrreducible τ.ρ),
    HasRepresentationLevelAtMost inferInstance τ.ρ hs R 2 ∧
    Nontrivial (NormalizerMultiplicity Mₐ
      (τ.ρ.comp (typeACompactNormalizerToOrthogonal (ι := J)))
      (Representation.trivial ℂ ↥Nₐ ℂ))}

/-- Lemma 12.1: the displayed exterior-square compact types together with
the trivial type detect spherical unitarity by Theorem 13.23.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem lemma12_1_proved_with_theorem13_23
    (f : Fin 2 ⊕ U ≃ J) (R : η → GroupLieAlgebra Iₖ K)
    (hR : ∃ a, R a = rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f) ∨
      R a = -rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hπ : IsSmoothLocallyFinite (I := Iₖ) π)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → π k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm π σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (h13_23 : IsNonnegativeOnCompactFamily (typeASphericalPetiteFDReps R) π B →
      IsUnitarizable π σ) :
    IsUnitarizable π σ ↔
      IsNonnegativeOnCompactFamily {τ | IsTypeAExteriorSquareType τ.ρ} π B := by
  apply spherical_unitarizable_iff_nonnegative_on_compactFamily
    _ π σ hπ hirr hsph v hv B hB hpos
  intro h
  apply h13_23
  intro τ hτ
  obtain ⟨hτs, hτi, hlevel, hnonzero⟩ := hτ
  let := hτi
  let := hnonzero
  have hclass := typeAOrthogonalCompact_exhaustion_of_reference_bound f inferInstance τ.ρ hτs
    (representationLevel_bound_of_generator_sign inferInstance τ.ρ hτs R 2 hlevel _ hR)
  rcases hclass with htrivial | hfamily
  · obtain ⟨e⟩ := htrivial
    intro x hx
    rw [iSup_intertwining_range_eq_of_equiv π e] at hx
    exact normalized_form_nonnegative_on_trivial_isotypic π hsph v hv B hpos x hx
  · exact h τ hfamily

end TypeA

end Langlands.RealCoveringGroups
