import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Path connectedness of the standard type A compact subgroup -/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The standard special orthogonal subgroup of the real special linear
group is path connected with the induced topology.

Blueprint: unitary_shimura.special_orthogonal_connected
-/
theorem pathConnectedSpace_specialLinearOrthogonalSubgroup :
    PathConnectedSpace ↥(specialLinearOrthogonalSubgroup J) := by
  let := pathConnectedSpace_standardSpecialOrthogonal (J := J)
  let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  apply e.surjective.pathConnectedSpace
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact continuous_subtype_val

end Langlands.RealCoveringGroups
