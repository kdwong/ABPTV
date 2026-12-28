import Mathlib.Data.Complex.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotients
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientRepresentationIrreducibility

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
theorem finite_normalizerCartanDenominator [Finite ↥(A ⊓ K)] :
    Finite (A.subgroupOf (K ⊓ Subgroup.normalizer A)) :=
  Finite.of_equiv ↥(A ⊓ K) ((normalizerCartanIntersectionEquiv A K).trans
    (MulEquiv.subgroupCongr (inf_comm K A))).symm.toEquiv

end Langlands.RealCoveringGroups
