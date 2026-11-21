import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap

/-! Target comparison for the literal multiplicity action of Definition 10.5. -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

set_option Elab.async false

variable {G F V W : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- A full compact equivalence from the prescribed inducing extension to
another target identifies the literal action of Definition 10.5 with the
full normalizer quotient action having that target. The compact source
representation and the original quotient group are retained. -/
def compactMultiplicityRepresentation_targetEquivNormalizer
    (A K : Subgroup G)
    (δ : Representation ℂ ↥(A ⊓ K) F)
    (μ₀ : Representation ℂ K F) (μ : Representation ℂ K V)
    (S : Representation ℂ K W)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)
    (T : Representation.Equiv μ₀ S) :
    Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
      (normalizerMultiplicityRepresentation (A.subgroupOf (K ⊓ Subgroup.normalizer A))
        (compactNormalizerTypeRestriction A K μ) (compactNormalizerTypeRestriction A K S)) := by
  let iN := Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
  let Tn : Representation.Equiv (compactNormalizerTypeRestriction A K μ₀)
      (compactNormalizerTypeRestriction A K S) :=
    Representation.Equiv.mk T.toLinearEquiv (fun n ↦ T.toIntertwiningMap.isIntertwining' (iN n))
  exact (compactMultiplicityRepresentationEquivNormalizer (μ := μ) hδ).symm.trans
    (normalizerMultiplicityEquiv (A.subgroupOf (K ⊓ Subgroup.normalizer A))
      (compactNormalizerTypeRestriction A K μ) Tn)

end Langlands.RealCoveringGroups
