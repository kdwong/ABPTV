import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Analysis.Normed.Module.Basic

/-! # Row estimates for the compact Casimir difference -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ} {L b t : ℝ} {j : ι}
  {D : ι → Module.End ℝ W} {F v : ι → W}

/-- A row with bounded sum of absolute values.

Blueprint: harish_chandra.difference_bound
-/
theorem row_bound
    (hL : (∑ i, ∑ k, |A i j k|) + ∑ k, |R j k| ≤ L) (hb : 0 ≤ b)
    {x : ι → ι → W} {y : ι → W}
    (hx : ∀ i k, ‖x i k‖ ≤ b) (hy : ∀ k, ‖y k‖ ≤ b) :
    ‖(∑ i, ∑ k, A i j k • x i k) + ∑ k, R j k • y k‖ ≤ L * b := by
  refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hL hb))
  simp only [add_mul, Finset.sum_mul]
  have hh (z : W) (hz : ‖z‖ ≤ b) (a : ℝ) : ‖a • z‖ ≤ |a| * b := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  exact add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ hh _ (hx i k) _)))
    ((norm_sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ hh _ (hy k) _))

/-- The norm of the difference on a bounded list.

Blueprint: harish_chandra.difference_bound
-/
theorem difference_bound
    (hL : (∑ i, ∑ k, |A i j k|) + ∑ k, |R j k| ≤ L) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hf : ∀ k, ‖F k‖ ≤ b) :
    ‖difference A R D t F j‖ ≤ L * b := by
  have htF (k) : ‖t • F k‖ ≤ b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (hf k)
  simpa only [difference, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.smul_sum, smul_comm _ t] using
    (row_bound (x := fun i k ↦ D i (F k)) (y := fun k ↦ t • F k) hL hb
      (fun i k ↦ (hn _ _).trans (hf k)) htF)

/-- The principal term of the difference on a perturbed family.

Blueprint: harish_chandra.difference_bound
-/
theorem difference_error
    (hL : (∑ i, ∑ k, |A i j k|) + ∑ k, |R j k| ≤ L) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hf : ∀ k, ‖F k‖ ≤ b) (he : ∀ k, ‖F k - v k‖ ≤ t * b) :
    ‖difference A R D t F j - ∑ i, ∑ k, A i j k • D i (v k)‖ ≤ L * (t * b) := by
  have htF (k) : ‖t • F k‖ ≤ t * b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hf k) ht
  change ‖((∑ i, ∑ k, A i j k • D i (F k)) + t • ∑ k, R j k • F k) - _‖ ≤ _
  rw [add_sub_right_comm (∑ i, ∑ k, A i j k • D i (F k))]
  simpa only [map_sub, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_comm _ t] using
    (row_bound (x := fun i k ↦ D i (F k - v k)) (y := fun k ↦ t • F k) hL (mul_nonneg ht hb)
      (fun i k ↦ (hn _ _).trans (he k)) htF)

end Langlands.HarishChandra.Casimir
