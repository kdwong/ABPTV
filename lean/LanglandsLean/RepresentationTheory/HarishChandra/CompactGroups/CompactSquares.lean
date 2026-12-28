import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirDifference
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Ring

/-! # Norm identities for the compact Casimir -/

noncomputable section

open RealInnerProductSpace

namespace Langlands.HarishChandra.Casimir

variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable [Fintype ι] {Y : ι → Module.End ℝ W} {c t : ℝ}

/-- The quadratic form of the negative sum of squares.

Blueprint: harish_chandra.compact_squares
-/
theorem inner_laplacian (hs : ∀ i x y, ⟪x, Y i y⟫ = -⟪Y i x, y⟫) (x y : W) :
    ⟪x, laplacian Y y⟫ = ∑ i, ⟪Y i x, Y i y⟫ := by
  simp only [laplacian, LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply,
    inner_neg_right, inner_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hs,neg_neg]

/-- Symmetry for the real compact form.

Blueprint: harish_chandra.compact_squares
-/
theorem laplacian_symmetric (hs : ∀ i x y, ⟪x, Y i y⟫ = -⟪Y i x, y⟫) :
    (laplacian Y).IsSymmetric := by
  intro x y
  rw [real_inner_comm y, inner_laplacian hs, inner_laplacian hs]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- On an eigenspace the squares of the scaled norms sum to the squared norm.

Blueprint: harish_chandra.compact_squares
-/
theorem scaled_squares (hs : ∀ i x y, ⟪x, Y i y⟫ = -⟪Y i x, y⟫)
    (hy : ∀ x, laplacian Y x = c • x) (ht : t^2 * c = 1) (x : W) :
    (∑ i, ‖(t • Y i) x‖^2) = ‖x‖^2 := by
  have hh := inner_laplacian hs x x
  rw [hy, real_inner_smul_right] at hh
  simp only [real_inner_self_eq_norm_sq] at hh
  simp only [LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  rw [← hh, ← mul_assoc,ht,one_mul]

/-- Each scaled generator is a contraction.

Blueprint: harish_chandra.compact_squares
-/
theorem scaled_contraction (hs : ∀ i x y, ⟪x, Y i y⟫ = -⟪Y i x, y⟫)
    (hy : ∀ x, laplacian Y x = c • x) (ht : t^2 * c = 1) (i : ι) (x : W) :
    ‖(t • Y i) x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← scaled_squares hs hy ht x]
  exact Finset.single_le_sum (f := fun j ↦ ‖(t • Y j) x‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

end Langlands.HarishChandra.Casimir
