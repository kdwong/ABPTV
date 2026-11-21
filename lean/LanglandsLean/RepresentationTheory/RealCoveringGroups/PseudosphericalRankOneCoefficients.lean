import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

private def rankOneOutwardProduct (a : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (((a + 2 * (j : ℝ) : ℝ) : ℂ) - z) /
    (((a + 2 * (j : ℝ) : ℝ) : ℂ) + z)

private theorem rankOneOutwardDenominator_ne_zero
    {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 ≤ z.re) (n : ℕ) :
    ((a + 2 * (n : ℝ) : ℝ) : ℂ) + z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem rankOneOutwardProduct_succ
    {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 ≤ z.re) (n : ℕ) :
    rankOneOutwardProduct a z (n + 1) * (((a + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
      rankOneOutwardProduct a z n * (((a + 2 * (n : ℝ) : ℝ) : ℂ) - z) := by
  conv_lhs => rw [rankOneOutwardProduct, Finset.prod_range_succ]
  rw [mul_assoc, div_mul_cancel₀ _ (rankOneOutwardDenominator_ne_zero ha hz n)]
  rfl

/-- The scalar on the compact weight κ + 2j, normalized to one at the
weight κ. The two products run outwards from that weight.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
def pseudosphericalRankOneCoefficient (κ : ℝ) (z : ℂ) : ℤ → ℂ
  | .ofNat n => rankOneOutwardProduct (1 + κ) z n
  | .negSucc n => rankOneOutwardProduct (1 - κ) z (n + 1)

private theorem pseudosphericalRankOneCoefficient_neg_natCast (κ : ℝ) (z : ℂ) (n : ℕ) :
    pseudosphericalRankOneCoefficient κ z (-(n : ℤ)) = rankOneOutwardProduct (1 - κ) z n := by
  cases n
  · simp [pseudosphericalRankOneCoefficient, rankOneOutwardProduct]
  · rfl

/-- On the closed right half-plane, the rank-one coefficients are the unique
normalized solution of the two outward weight recurrences. In particular
the statement includes the reducibility parameters on this half-plane.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem existsUnique_pseudosphericalRankOneCoefficient
    (κ : ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 1) (z : ℂ) (hz : 0 ≤ z.re) :
    ∃! c : ℤ → ℂ, c 0 = 1 ∧
      (∀ n : ℕ, c ((n + 1 : ℕ) : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
        c (n : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) - z)) ∧
      ∀ n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
        c (-(n : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) - z) := by
  let c := pseudosphericalRankOneCoefficient κ z
  have hp : 0 < 1 + κ := by linarith
  have hm : 0 < 1 - κ := by linarith
  have hc₀ : c 0 = 1 := by simp [c, pseudosphericalRankOneCoefficient, rankOneOutwardProduct]
  have hc₁ (n : ℕ) : c ((n + 1 : ℕ) : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
      c (n : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) - z) :=
    rankOneOutwardProduct_succ hp hz n
  have hc₂ (n : ℕ) : c (-((n + 1 : ℕ) : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
      c (-(n : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) - z) := by
    simp only [c, pseudosphericalRankOneCoefficient_neg_natCast]
    exact rankOneOutwardProduct_succ hm hz n
  refine ⟨c, ⟨hc₀, hc₁, hc₂⟩, ?_⟩
  rintro d ⟨hd₀, hd₁, hd₂⟩
  funext i
  induction i using Int.induction_on with
  | zero => exact hd₀.trans hc₀.symm
  | succ n hn =>
      apply mul_right_cancel₀ (rankOneOutwardDenominator_ne_zero hp hz n)
      rw [← Int.natCast_succ, hd₁, hc₁, hn]
  | pred n hn =>
      apply mul_right_cancel₀ (rankOneOutwardDenominator_ne_zero hm hz n)
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, hd₂, hc₂, hn]

/-- On the compact weight lattice κ + 2ℤ, the normalized
rank-one coefficients satisfy the raising and lowering intertwining
identities between parameters $z$ and $-z$.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem pseudosphericalRankOneCoefficient_intertwining
    (κ : ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 1) (z : ℂ) (hz : 0 ≤ z.re) :
    let c := pseudosphericalRankOneCoefficient κ z
    let w (j : ℤ) : ℂ := (κ : ℂ) + 2 * (j : ℂ)
    (∀ j : ℤ, c (j + 1) * (z + 1 + w j) = c j * (-z + 1 + w j)) ∧
      ∀ j : ℤ, c (j - 1) * (z + 1 - w j) = c j * (-z + 1 - w j) := by
  intro c w
  have hp : 0 < 1 + κ := by linarith
  have hm : 0 < 1 - κ := by linarith
  have hraise (j : ℤ) : c (j + 1) * (z + 1 + w j) = c j * (-z + 1 + w j) := by
    by_cases hj : 0 ≤ j
    · let n := j.toNat
      have h : j = (n : ℤ) := by dsimp [n]; omega
      have h₁ : j + 1 = ((n + 1 : ℕ) : ℤ) := by omega
      rw [h₁, h]
      have he : c ((n + 1 : ℕ) : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
          c (n : ℤ) * (((1 + κ + 2 * (n : ℝ) : ℝ) : ℂ) - z) :=
        rankOneOutwardProduct_succ hp hz n
      simp only [w]
      push_cast at he ⊢
      linear_combination he
    · let n := (-j - 1).toNat
      have h : j = -((n + 1 : ℕ) : ℤ) := by dsimp [n]; omega
      have h₁ : j + 1 = -(n : ℤ) := by omega
      rw [h₁, h]
      have he : c (-((n + 1 : ℕ) : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) + z) =
          c (-(n : ℤ)) * (((1 - κ + 2 * (n : ℝ) : ℝ) : ℂ) - z) := by
        simp only [c, pseudosphericalRankOneCoefficient_neg_natCast]
        exact rankOneOutwardProduct_succ hm hz n
      simp only [w]
      push_cast at he ⊢
      linear_combination he
  refine ⟨hraise, fun j ↦ ?_⟩
  have h := hraise (j - 1)
  simp only [sub_add_cancel, w, Int.cast_sub, Int.cast_one] at h ⊢
  linear_combination h


end Langlands.RealCoveringGroups
