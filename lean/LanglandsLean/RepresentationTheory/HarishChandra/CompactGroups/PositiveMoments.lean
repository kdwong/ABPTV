import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveBump
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-! # An upper bound from successive compact moments -/

noncomputable section

open MeasureTheory Set

namespace Langlands.HarishChandra.Jacquet

variable {L : Type*} [TopologicalSpace L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] (μ : Measure L)
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A nonnegative continuous function with nonincreasing moments is at most one.

Blueprint: harish_chandra.positive_moments
-/
theorem positive_moments (w : L → ℝ) (hc : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hm : ∀ n : ℕ, (∫ x, w x ^ (n+1) ∂μ) ≤ ∫ x, w x ^ n ∂μ) (x : L) : w x ≤ 1 := by
  by_contra! hx
  let d := fun y ↦ max (w y - 1) 0
  have hd : Continuous d := (hc.sub continuous_const).max continuous_const
  have hi := hd.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hpos : 0 < ∫ y, d y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ ↦ le_max_right _ _) hi).mpr
    exact (isOpen_ne_fun hd (continuous_const (y := (0:ℝ)))).measure_pos μ
      ⟨x,ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))⟩
  let M := fun n : ℕ ↦ ∫ y, w y ^ n ∂μ
  have hle (n : ℕ) : M n ≤ M 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hm n).trans ih
  obtain ⟨n,hn⟩ := exists_nat_gt (M 0 / ∫ y, d y ∂μ)
  have H : (n : ℝ) * (∫ y, d y ∂μ) ≤ M n := by
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul _) ((hc.pow n).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun y ↦ ?_
    unfold d
    rcases le_total (w y - 1) 0 with h|h
    · rw [max_eq_right h,mul_zero]
      exact pow_nonneg (hp y) n
    rw [max_eq_left h]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_sub_le_pow (by linarith [hp y] : -1 ≤ w y) n)
  exact ((div_lt_iff₀ hpos).mp hn).not_ge (H.trans (hle n))

end Langlands.HarishChandra.Jacquet
