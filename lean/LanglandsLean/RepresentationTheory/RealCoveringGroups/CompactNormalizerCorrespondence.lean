import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence

/-!
# The correspondence for the actual compact normalizer

ABPTV Lemma 10.2 specialized to the literal subgroups `K ∩ N_G(A)` and `K ∩ A`.
The extending compact representation is an input; its geometric construction
is not asserted here. The quotient is the actual normalizer quotient.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped TensorProduct

variable {G F E V : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V] (A K : Subgroup G)

/-- Inclusion of the actual Cartan intersection into its compact normalizer.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def compactCartanNormalizerInclusion : ↥(K ⊓ A) →* ↥(K ⊓ Subgroup.normalizer A) :=
  Subgroup.inclusion (inf_le_inf_left K A.le_normalizer)

/-- The extending compact representation restricted to its actual normalizer.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
abbrev compactNormalizerTypeRestriction (μ : Representation ℂ K F) :
    Representation ℂ ↥(K ⊓ Subgroup.normalizer A) F :=
  μ.comp (Subgroup.inclusion (show K ⊓ Subgroup.normalizer A ≤ K from inf_le_left))

/-- Transport of a literal Cartan-intersection intertwiner to the quotient denominator.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def compactNormalizerIntertwiner (μ : Representation ℂ K F)
    (τ : Representation ℂ ↥(K ⊓ Subgroup.normalizer A) V)
    (f : IntertwiningMap
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))
      (τ.comp (compactCartanNormalizerInclusion A K))) :
    IntertwiningMap
      ((compactNormalizerTypeRestriction A K μ).comp
        (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype)
      (τ.comp (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype) where
  toLinearMap := f.toLinearMap
  isIntertwining' d := f.isIntertwining' (normalizerCartanIntersectionEquiv A K d)

/-- Transport back to the actual Cartan intersection, without changing the linear map.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def compactCartanIntertwiner (μ : Representation ℂ K F)
    (τ : Representation ℂ ↥(K ⊓ Subgroup.normalizer A) V)
    (f : IntertwiningMap
      ((compactNormalizerTypeRestriction A K μ).comp
        (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype)
      (τ.comp (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype)) :
    IntertwiningMap
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))
      (τ.comp (compactCartanNormalizerInclusion A K)) where
  toLinearMap := f.toLinearMap
  isIntertwining' d := f.isIntertwining' ((normalizerCartanIntersectionEquiv A K).symm d)

/-- The irreducible correspondence on the actual compact-normalizer quotient.
The subgroup finiteness and irreducibility needed for the abstract theorem are
derived from the literal compact Cartan intersection and its given type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem compactNormalizer_irreducible_correspondence [Finite ↥(K ⊓ A)]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    (μ : Representation ℂ K F)
    [IsIrreducible (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))]
    (σ : Representation ℂ
      (↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)) E)
    [IsIrreducible σ]
    (τ : Representation ℂ ↥(K ⊓ Subgroup.normalizer A) V) [IsIrreducible τ]
    (f : IntertwiningMap
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))
      (τ.comp (compactCartanNormalizerInclusion A K)))
    (hf : Function.Injective f) :
    let D := A.subgroupOf (K ⊓ Subgroup.normalizer A)
    let μN := compactNormalizerTypeRestriction A K μ
    IsIrreducible (normalizerTensorRepresentation D μN σ) ∧
    (∃ a : IntertwiningMap
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))
      ((normalizerTensorRepresentation D μN σ).comp (compactCartanNormalizerInclusion A K)),
      Function.Injective a) ∧
    IsIrreducible (normalizerMultiplicityRepresentation D μN τ) ∧
    Nonempty (Representation.Equiv σ
      (normalizerMultiplicityRepresentation D μN (normalizerTensorRepresentation D μN σ))) ∧
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation D μN (normalizerMultiplicityRepresentation D μN τ)) τ) := by
  let D := A.subgroupOf (K ⊓ Subgroup.normalizer A)
  let μN := compactNormalizerTypeRestriction A K μ
  have : Finite D := finite_normalizerCartanDenominator A K
  have : IsIrreducible (μN.comp D.subtype) := normalizerCartanRestriction_irreducible A K μ
  have h := normalizer_irreducible_correspondence D μN σ τ
    (compactNormalizerIntertwiner A K μ τ f) hf
  obtain ⟨hi, ⟨a, ha⟩, hm, hu, he⟩ := h
  exact ⟨hi, ⟨compactCartanIntertwiner A K μ (normalizerTensorRepresentation D μN σ) a, ha⟩,
    hm, hu, he⟩

end Langlands.RealCoveringGroups