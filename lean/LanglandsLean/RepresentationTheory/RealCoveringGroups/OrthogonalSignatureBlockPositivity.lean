import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-! # The determinant of the positive block of a split orthogonal matrix -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ

/-- The signature form in its positive and negative blocks. -/
theorem indefiniteDiagonal_eq_fromBlocks :
    B = Matrix.fromBlocks (1 : Matrix T T ℝ) 0 0 (- (1 : Matrix J J ℝ)) := by
  ext (i | i) (j | j) <;>
    simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply, Matrix.one_apply] <;>
    split_ifs <;> simp_all

private theorem toBlocks₁₁_det_ne_zero_of_preserves_signature (g : M)
    (hg : gᵀ * B * g = B) : g.toBlocks₁₁.det ≠ 0 := by
  classical
  let P := g.toBlocks₁₁
  let R := g.toBlocks₂₁
  have hGram : Pᵀ * P = 1 + Rᵀ * R := by
    apply sub_eq_iff_eq_add.mp
    have h := congrArg (fun A : M ↦ A.toBlocks₁₁) hg
    rw [indefiniteDiagonal_eq_fromBlocks, ← Matrix.fromBlocks_toBlocks g, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simpa [P, R, Matrix.toBlocks_fromBlocks₁₁, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg]
      using h
  have hzero (v : T → ℝ) (hv : P *ᵥ v = 0) : v = 0 := by
    have h := congrArg (fun A : Matrix T T ℝ ↦ v ⬝ᵥ (A *ᵥ v)) hGram
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, Matrix.dotProduct_transpose_mulVec, hv, dotProduct_zero] at h
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hrr : 0 ≤ (R *ᵥ v) ⬝ᵥ (R *ᵥ v) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((R *ᵥ v) i)
    exact dotProduct_self_eq_zero.mp (by linarith)
  have hinj : Function.Injective (fun v : T → ℝ ↦ P *ᵥ v) := by
    intro v w h
    change P *ᵥ v = P *ᵥ w at h
    apply sub_eq_zero.mp
    apply hzero
    rw [Matrix.mulVec_sub, h, sub_self]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

set_option backward.isDefEq.respectTransparency false in
/-- The upper-left block of a connected family of signature-preserving
matrices through the identity has positive determinant.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem orthogonalMatrix_toBlocks₁₁_det_pos_of_connected
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (x₀ : X)
    (f : X → M) (hf : Continuous f) (h₀ : f x₀ = 1)
    (hform : ∀ x, (f x)ᵀ * B * f x = B) (x : X) :
    0 < (f x).toBlocks₁₁.det := by
  let d (y : X) := (f y).toBlocks₁₁.det
  have hblock : Continuous (fun y ↦ (f y).toBlocks₁₁) := continuous_matrix fun i j ↦ by
    change Continuous (fun y ↦ f y (.inl i) (.inl j))
    exact hf.matrix_elem (.inl i) (.inl j)
  have hd : Continuous d := hblock.matrix_det
  have h₁ : d x₀ = 1 := by
    change (f x₀).toBlocks₁₁.det = 1
    have hone : (1 : M).toBlocks₁₁ = (1 : Matrix T T ℝ) := by
      ext i j
      simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    rw [h₀, hone, Matrix.det_one]
  have hne (y : X) : d y ≠ 0 := toBlocks₁₁_det_ne_zero_of_preserves_signature _ (hform y)
  change 0 < d x
  by_contra! hx
  have hr := (isPreconnected_range hd).ordConnected.out (Set.mem_range_self x)
    (show (1 : ℝ) ∈ Set.range d from ⟨x₀, h₁⟩)
    (show (0 : ℝ) ∈ Set.Icc (d x) 1 from ⟨hx, zero_le_one⟩)
  obtain ⟨y, hy⟩ := hr
  exact hne y hy

end Langlands.RealCoveringGroups
