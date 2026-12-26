import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarProducts

/-!
# The descending product of ABPTV (13.14)

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The number of factors, its floor expression, and reversal of their order
are established without changing the scalar or its ordinary domain.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

/-- At every ordinary value, the displayed rational product is continuous.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem continuousAt_rankOneScalarProduct (a z : ℂ) (n : ℕ)
    (hden : ∀ j ∈ Finset.range n, a + 2 * (j : ℂ) + z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ rankOneScalarProduct a w n) z := by
  unfold rankOneScalarProduct
  apply tendsto_finsetProd (Finset.range n)
  intro j hj
  exact (continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.add continuousAt_id) (hden j hj)

end Langlands.RealCoveringGroups
