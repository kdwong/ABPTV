import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # The scalar integral for a possibly nonreduced rank one system -/

noncomputable section

open MeasureTheory Module

namespace Langlands.RealCoveringGroups.Iwasawa

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

set_option maxHeartbeats 550000 in
/-- The second space is the possibly zero space of the double root.

Blueprint: unitary_shimura.rank_one_decay
-/
theorem rank_one_integrable {s : ℝ}
    (hs : (finrank ℝ E : ℝ) + 2 * finrank ℝ F < 4*s) :
    Integrable (fun p : E × F ↦ ((1 + ‖p.1‖ ^ 2) ^ 2 + ‖p.2‖ ^ 2) ^ (-s)) (μ.prod ν) := by
  let a : ℝ := (finrank ℝ E + 4*s - 2 * finrank ℝ F) / 2
  let b : ℝ := 2*s - a / 2
  have ha : (finrank ℝ E : ℝ) < a := by unfold a; linarith
  have hb : (finrank ℝ F : ℝ) < b := by unfold b a; linarith
  have h₁ := integrable_rpow_neg_one_add_norm_sq (μ := μ) ha
  have h₂ := integrable_rpow_neg_one_add_norm_sq (μ := ν) hb
  refine (h₁.mul_prod h₂).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  let x := 1 + ‖p.1‖ ^ 2
  let y := 1 + ‖p.2‖ ^ 2
  let D := x ^ 2 + ‖p.2‖ ^ 2
  have hpos : 0 < x := by unfold x; positivity
  have hpy : 0 < y := by unfold y; positivity
  have hx : x^2 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  have hy : y ≤ D := by
    have h : 1 ≤ x := le_add_of_nonneg_right (sq_nonneg _)
    exact add_le_add_left (by nlinarith : 1 ≤ x^2) _
  have hd := lt_of_lt_of_le hpy hy
  have hpx := lt_of_le_of_lt (finrank ℝ E).cast_nonneg ha
  have hpp := lt_of_le_of_lt (finrank ℝ F).cast_nonneg hb
  change ‖D ^ (-s)‖ ≤ x ^ (-a / 2) * y ^ (-b / 2)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd.le _), show -s = -a/4 + -b/2 by unfold b; ring,
    Real.rpow_add hd]
  have hxp : D ^ (-a/4) ≤ x ^ (-a/2) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hx (show -a/4 ≤ 0 by linarith)
    rw [← Real.rpow_natCast_mul hpos.le, show ((2 : ℕ) : ℝ) * (-a / 4) = -a / 2 by norm_num; ring] at h
    exact h
  exact mul_le_mul hxp (Real.rpow_le_rpow_of_nonpos hpy hy (by linarith))
    (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hpos.le _)

/-- Strict positivity of the inducing parameter gives absolute convergence.

Blueprint: unitary_shimura.rank_one_decay
-/
theorem rank_one_parameter {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : E × F ↦ ((1 + ‖p.1‖ ^ 2) ^ 2 + ‖p.2‖ ^ 2) ^
      (-(((finrank ℝ E : ℝ) + 2 * finrank ℝ F) / 4 + t / 2))) (μ.prod ν) :=
  rank_one_integrable μ ν (by linarith)

end Langlands.RealCoveringGroups.Iwasawa
