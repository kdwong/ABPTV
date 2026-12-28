import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.ActualNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerCorrespondence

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

end Langlands.RealCoveringGroups
