import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarProducts
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The descending product of ABPTV (13.14)

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The number of factors, its floor expression, and reversal of their order
are established without changing the scalar or its ordinary domain.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

/-- The outward product is exactly (13.14), including its integer upper bound.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneScalarProduct_descending {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 1)
    (n : ℕ) (hn : 0 < n) (z : ℂ) :
    rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n =
      ∏ j ∈ Finset.range (⌊(κ + 2 * (n : ℝ) - 1) / 2⌋₊ + 1),
        ((((κ + 2 * (n : ℝ) - 1 - 2 * (j : ℝ)) : ℝ) : ℂ) - z) /
          ((((κ + 2 * (n : ℝ) - 1 - 2 * (j : ℝ)) : ℝ) : ℂ) + z) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnonneg : 0 ≤ (κ + 2 * (n : ℝ) - 1) / 2 := by linarith
  have hfloor : ⌊(κ + 2 * (n : ℝ) - 1) / 2⌋₊ = n - 1 := by
    apply (Nat.floor_eq_iff hnonneg).mpr
    rw [hcast]
    constructor <;> linarith
  rw [hfloor, Nat.sub_add_cancel (by omega : 1 ≤ n), rankOneScalarProduct_reverse]
  apply Finset.prod_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hsub : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℂ) := by
    rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  rw [hsub]
  congr 1 <;> push_cast <;> ring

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
