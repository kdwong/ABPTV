import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactSquares
import Mathlib.Analysis.Real.Sqrt

/-! # Frequency bounds in compact directions -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Z : ι → Module.End ℝ W} {Y : Module.End ℝ W} {c b r : ℝ}

/-- An estimate on a real linear combination in a single compact eigenspace.

Blueprint: harish_chandra.direction_bound
-/
theorem direction_norm (hs : ∀ i x y, ⟪x, Z i y⟫ = -⟪Z i x, y⟫)
    (hz : ∀ x, laplacian Z x = c • x) (hb : c ≤ b)
    (t : ι → ℝ) (hY : ∀ x, Y x = ∑ i, t i • Z i x) (x : W) :
    ‖Y x‖ ≤ (∑ i, |t i|) * Real.sqrt b * ‖x‖ := by
  have hh := inner_laplacian hs x x
  rw [hz,real_inner_smul_right] at hh
  simp only [real_inner_self_eq_norm_sq] at hh
  have he (i : ι) : ‖Z i x‖ ≤ Real.sqrt b * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),mul_pow]
    refine (Finset.single_le_sum (f := fun j ↦ ‖Z j x‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ?_
    rw [← hh]
    exact mul_le_mul_of_nonneg_right (hb.trans (show b ≤ (Real.sqrt b)^2 by
      rcases le_total b 0 with h | h
      · exact h.trans (sq_nonneg _)
      · exact (Real.sq_sqrt h).symm.le)) (sq_nonneg _)
  rw [hY,mul_assoc,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

/-- A square eigenvalue bounds the absolute frequency.

Blueprint: harish_chandra.direction_bound
-/
theorem direction_bound (hs : ∀ i x y, ⟪x, Z i y⟫ = -⟪Z i x, y⟫)
    (hz : ∀ x, laplacian Z x = c • x) (hb : c ≤ b)
    (t : ι → ℝ) (hY : ∀ x, Y x = ∑ i, t i • Z i x)
    (hr : 0 ≤ r) {x : W} (hx : x ≠ 0) (he : Y (Y x) = -r • x) :
    Real.sqrt r ≤ (∑ i, |t i|) * Real.sqrt b := by
  let M := (∑ i, |t i|) * Real.sqrt b
  have hm : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)
  have hn (y) : ‖Y y‖ ≤ M * ‖y‖ := direction_norm hs hz hb t hY y
  have h := (hn (Y x)).trans (mul_le_mul_of_nonneg_left (hn x) hm)
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hr,← mul_assoc,← sq] at h
  exact (Real.sqrt_le_iff.mpr ⟨hm,le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)⟩)

end Langlands.HarishChandra.Casimir
