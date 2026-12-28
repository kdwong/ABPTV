import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Real scalar products of three compact infinitesimal actions -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable {D : ι → Module.End ℝ W} {u : W} {e b : ℝ}

/-- Three nearly commuting skew symmetric operators.

Blueprint: harish_chandra.skew_products
-/
theorem skew_triple (hu : ‖u‖ = 1)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hc : ∀ i j, ‖D i (D j u) - D j (D i u)‖ ≤ e) (i j k : ι) :
    |⟪D j u, D i (D k u)⟫| ≤ 2 * e := by
  have he := (norm_nonneg _).trans (hc i j)
  have h (a b c : ι) :
      |⟪D b u, D a (D c u)⟫ + ⟪D a u, D c (D b u)⟫| ≤ e := by
    rw [hs c, real_inner_comm (D b u) (D c (D a u)), ← sub_eq_add_neg, ← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans
      ((mul_le_mul ((hn b u).trans_eq hu) (hc a c) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  rw [abs_le]
  have h₁ := abs_le.mp (h i j k)
  have h₂ := abs_le.mp (h k i j)
  have h₃ := abs_le.mp (h j k i)
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,he]

/-- The estimate for a perturbed family of vectors.

Blueprint: harish_chandra.skew_products
-/
theorem skew_mixed (hu : ‖u‖ = 1)
    (hs : ∀ i x y, ⟪x, D i y⟫ = -⟪D i x, y⟫)
    (hn : ∀ i x, ‖D i x‖ ≤ ‖x‖)
    (hc : ∀ i j, ‖D i (D j u) - D j (D i u)‖ ≤ e)
    {F : ι → W} (he : ∀ j, ‖F j - D j u‖ ≤ e) (hb : ∀ j, ‖F j‖ ≤ b) (i j k : ι) :
    |⟪F j, D i (F k)⟫| ≤ (b + 3) * e := by
  have h₁ := abs_le.mp (skew_triple hu hs hn hc i j k)
  have h₂ := abs_le.mp ((abs_real_inner_le_norm (F j - D j u) (D i (F k))).trans
    (mul_le_mul (he j) ((hn i _).trans (hb k)) (norm_nonneg _)
      ((norm_nonneg _).trans (he j))))
  have h₃ := abs_le.mp ((abs_real_inner_le_norm (D j u) (D i (F k - D k u))).trans
    (mul_le_mul ((hn j _).trans_eq hu) ((hn i _).trans (he k)) (norm_nonneg _) zero_le_one))
  simp only [map_sub, inner_sub_left, inner_sub_right] at h₂ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end Langlands.HarishChandra.Casimir
