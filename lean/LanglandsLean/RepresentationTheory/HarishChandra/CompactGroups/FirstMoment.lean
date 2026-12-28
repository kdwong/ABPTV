import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SkewProducts
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferenceBound
import Mathlib.Tactic.Positivity

/-! # The first moment of the compact Casimir difference -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [Fintype ι] {A : ι → ι → ι → ℝ} {R : ι → ι → ℝ}
  {D : ι → Module.End ℝ W} {F : ι → W} {u : W} {L b t : ℝ}

/-- Commutation to within order $t$ bounds the first moment by a multiple of $t$.

Blueprint: harish_chandra.first_moment
-/
theorem first_moment
    (hL : ∀ j, (∑ i, ∑ k, |A i j k|) + ∑ k, |R j k| ≤ L)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : ‖u‖ = 1)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hc : ∀ i k, ‖D i (D k u) - D k (D i u)‖ ≤ t * b)
    (he : ∀ k, ‖F k - D k u‖ ≤ t * b) (hf : ∀ k, ‖F k‖ ≤ b) :
    (∑ j, ⟪F j, difference A R D t F j⟫) ≤
      (Fintype.card ι : ℝ) * L * (b+3) * b * t := by
  have h (j : ι) : ⟪F j, difference A R D t F j⟫ ≤ L * ((b+3) * (t*b)) := by
    have hh (k) : ‖t * ⟪F j, F k⟫‖ ≤ (b+3) * (t*b) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
      have h₁ := (abs_real_inner_le_norm (F j) (F k)).trans
        (mul_le_mul (hf _) (hf _) (norm_nonneg _) hb)
      linarith only [mul_le_mul_of_nonneg_left h₁ ht,mul_nonneg ht hb]
    have hz := row_bound (x := fun i k ↦ ⟪F j, D i (F k)⟫)
      (y := fun k ↦ t * ⟪F j, F k⟫) (hL j) (by positivity : 0 ≤ (b+3)*(t*b))
      (fun i k ↦ by rw [Real.norm_eq_abs]; exact skew_mixed hu hs hn hc he hf i j k) hh
    refine (le_abs_self _).trans ?_
    simpa only [difference, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_sum,
      real_inner_smul_right, Real.norm_eq_abs, smul_eq_mul, Finset.mul_sum, mul_left_comm _ t]
      using hz
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end Langlands.HarishChandra.Casimir
