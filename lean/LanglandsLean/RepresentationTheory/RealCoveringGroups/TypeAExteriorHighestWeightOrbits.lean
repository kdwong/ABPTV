import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactExteriorDegrees

/-! # Compact orbits of orthogonal exterior highest-weight vectors -/

noncomputable section

open Module Set
open scoped ContDiff Manifold Pointwise TensorProduct

namespace Langlands.RealCoveringGroups

/-- The weight with first `k` coordinates equal to two, with the
specified sign on the final coordinate of the rank-`l` compact torus.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
def typeAExteriorHighestWeight {l : ℕ} (k : ℕ) (negativeLast : Bool)
    (i : Fin l) : ℤ :=
  if i.val < k then
    if negativeLast = true ∧ i.val + 1 = l then -2 else 2
  else 0

end Langlands.RealCoveringGroups
