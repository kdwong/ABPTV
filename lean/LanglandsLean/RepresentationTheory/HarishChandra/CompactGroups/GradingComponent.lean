import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferenceBound
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # The compact Casimir difference in the positive split direction -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [Fintype ι] {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ}
  {D : ι → Module.End ℝ W} {F : ι → W} {u : W} {L b t : ℝ}

/-- A large component in the grading direction.

Blueprint: harish_chandra.grading_component
-/
theorem grading_component
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : ‖u‖ = 1)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hsq : (∑ i, ‖D i u‖^2) = 1)
    (he : ∀ k, ‖F k - D k u‖ ≤ t * b) (hf : ∀ k, ‖F k‖ ≤ b)
    (h : ι) (hA : ∀ i k, i ≠ k → A i h k = 0)
    (hZ : ∀ i, A i h i ≤ -1 ∨ (A i h i = 0 ∧ ‖D i u‖ ≤ t * b))
    (hL : (∑ i, ∑ k, |A i h k|) + ∑ k, |R h k| ≤ L) :
    1 ≤ ((Fintype.card ι : ℝ)*b^2 + L*b)*t + ‖difference A R D t F h‖ := by
  let X (i : ι) := ∑ k, A i h k • D i (D k u)
  have h₁ (i) : ‖D i u‖^2 ≤ ⟪u, X i⟫ + t*b^2 := by
    have hX : X i = A i h i • D i (D i u) := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ by
        rw [hA i k (Ne.symm hk), zero_smul]
    rw [hX, real_inner_smul_right, hs, real_inner_self_eq_norm_sq]
    rcases hZ i with h | ⟨ha,hi⟩
    · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖D i u‖),
        mul_nonneg ht (sq_nonneg b)]
    rw [ha,zero_mul,zero_add]
    have ht2 : t^2 ≤ t := pow_le_of_le_one ht ht' (by decide)
    linarith only [sq_le_sq' ((neg_nonpos.mpr (mul_nonneg ht hb)).trans (norm_nonneg _)) hi,
      mul_le_mul_of_nonneg_right ht2 (sq_nonneg b)]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h₁ i)
  rw [hsq, Finset.sum_add_distrib, ← inner_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h₂
  let y := difference A R D t F h
  have h₃ : ‖y - ∑ i, X i‖ ≤ L * (t*b) :=
    difference_error (v := fun k ↦ D k u) hL hb ht hn hf he
  have h₄ := (abs_real_inner_le_norm u _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  have h₅ := abs_real_inner_le_norm u y
  rw [hu, inner_sub_right] at h₄
  rw [hu] at h₅
  change 1 ≤ _ + ‖y‖
  linarith only [h₂, (abs_le.mp h₄).1, (abs_le.mp h₅).2]

end Langlands.HarishChandra.Casimir
