import Mathlib.Data.Complex.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! # The actual compact-normalizer denominator

The denominator in the normalizer quotient is the actual Cartan intersection,
not a replacement finite group. These transports connect the abstract Clifford
construction to the subgroups used in ABPTV Lemma 10.2.
-/

namespace Langlands.RealCoveringGroups
variable {G F : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  (A K : Subgroup G)

/-- The Cartan denominator in the compact normalizer is the compact Cartan intersection.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerCartanIntersectionEquiv :
    A.subgroupOf (K ⊓ Subgroup.normalizer A) ≃* ↥(K ⊓ A) where
  toFun x := ⟨x.val.val, x.val.property.1, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1, A.le_normalizer x.property.2⟩, x.property.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl

/-- Finiteness of the actual Cartan intersection gives finiteness of the normalizer denominator.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem finite_normalizerCartanDenominator [Finite ↥(K ⊓ A)] :
    Finite (A.subgroupOf (K ⊓ Subgroup.normalizer A)) :=
  Finite.of_equiv ↥(K ⊓ A) (normalizerCartanIntersectionEquiv A K).symm.toEquiv

/-- Restriction through the actual normalizer denominator agrees with restriction to `K ∩ A`.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerCartanRestriction_eq (μ : Representation ℂ K F) :
    (μ.comp (Subgroup.inclusion (show K ⊓ Subgroup.normalizer A ≤ K from inf_le_left))).comp
        (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype =
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left))).comp
        (normalizerCartanIntersectionEquiv A K).toMonoidHom := rfl

/-- Irreducibility of the compact Cartan type transports to the actual quotient denominator.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerCartanRestriction_irreducible (μ : Representation ℂ K F)
    [Representation.IsIrreducible
      (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))] :
    Representation.IsIrreducible
      ((μ.comp (Subgroup.inclusion (show K ⊓ Subgroup.normalizer A ≤ K from inf_le_left))).comp
        (A.subgroupOf (K ⊓ Subgroup.normalizer A)).subtype) := by
  rw [normalizerCartanRestriction_eq]
  exact (irreducible_comp_surjective_iff
    (normalizerCartanIntersectionEquiv A K).toMonoidHom
    (normalizerCartanIntersectionEquiv A K).surjective
    (μ.comp (Subgroup.inclusion (show K ⊓ A ≤ K from inf_le_left)))).mpr inferInstance

end Langlands.RealCoveringGroups