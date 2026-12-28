import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! # The compact Lie bracket on a rescaled dual -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : ι → Module.End ℝ V} {T : ι → Module.End ℝ W}
  {d : ι → ι → ι → ℝ} {t b : ℝ}

/-- The order of the two infinitesimal actions reverses on the dual.

Blueprint: harish_chandra.scaled_bracket
-/
theorem transpose_bracket (h : ∀ i j v, Y i (Y j v) - Y j (Y i v) =
    ∑ k, d i j k • Y k v) (i j : ι) (q : Module.Dual ℝ V) :
    (Y i).dualMap ((Y j).dualMap q) - (Y j).dualMap ((Y i).dualMap q) =
    -(∑ k, d i j k • (Y k).dualMap q) := by
  ext v
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← neg_sub, ← map_sub, h, map_sum]
  simp only [map_smul]

/-- A linear combination of vectors in the unit ball.

Blueprint: harish_chandra.scaled_bracket
-/
theorem combination_bound {r : ι → ℝ} {w : ι → W} (hr : (∑ k, |r k|) ≤ b)
    (hw : ∀ k, ‖w k‖ ≤ 1) : ‖∑ k, r k • w k‖ ≤ b := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans hr)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw k)

/-- A uniform estimate for the compact bracket after rescaling.

Blueprint: harish_chandra.scaled_bracket
-/
theorem scaled_bracket
    (h : ∀ i j v, T i (T j v) - T j (T i v) = -(∑ k, d i j k • T k v))
    (hb : ∀ i j, (∑ k, |d i j k|) ≤ b) (ht : 0 ≤ t)
    (hn : ∀ i x, ‖(t • T i) x‖ ≤ ‖x‖)
    {u : W} (hu : ‖u‖ = 1) (i j : ι) :
    ‖(t • T i) ((t • T j) u) - (t • T j) ((t • T i) u)‖ ≤ t * b := by
  have he : (t • T i) ((t • T j) u) - (t • T j) ((t • T i) u) =
      -(t • ∑ k, d i j k • (t • T k) u) := by
    simp only [LinearMap.smul_apply, map_smul, ← smul_sub, h, smul_neg]
    simp only [Finset.smul_sum, smul_comm _ t]
  rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (combination_bound (hb i j) fun k ↦ (hn k u).trans_eq hu) ht

end Langlands.HarishChandra.Casimir
