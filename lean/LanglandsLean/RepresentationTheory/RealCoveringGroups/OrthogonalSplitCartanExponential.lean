import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootUnipotentDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Exponential of the paired split orthogonal Cartan -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
set_option quotPrecheck false in
local notation "L[" e "," x "]" =>
  (Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
    (orthogonalProductSplitDiagonal e x)ᵀ 0 : M)

set_option backward.isDefEq.respectTransparency false in
/-- The matrix exponential in a split orthogonal Cartan direction has
the paired hyperbolic form.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exp_orthogonalSplitCartanDirection (e : J ↪ T) (x : J → ℝ) (t : ℝ) :
    NormedSpace.exp (t • L[e,x]) = orthogonalSplitCartanCurve e x t := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  have h0 : orthogonalSplitCartanCurve e x 0 = 1 := by
    simp [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, Function.extend_const,
      orthogonalProductSplitDiagonal]
    exact Matrix.fromBlocks_one
  exact (oneParameter_algebra_eq_exp (orthogonalSplitCartanCurve e x) L[e,x] h0
    (orthogonalSplitCartanMatrix_cosh_sinh_add e x) (hasDerivAt_orthogonalSplitCartanCurve_zero e x)
    t).symm

/-- The split Cartan exponential attains every paired diagonal
upper-right block.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_exp_orthogonalSplitCartanDirection_toBlocks₁₂ (e : J ↪ T) (b : J → ℝ) :
    ∃ x : J → ℝ, (NormedSpace.exp L[e,x]).toBlocks₁₂ = orthogonalProductSplitDiagonal e b := by
  refine ⟨fun j ↦ Real.arsinh (b j), ?_⟩
  rw [← one_smul ℝ (L[e,fun j ↦ Real.arsinh (b j)]), exp_orthogonalSplitCartanDirection]
  simp [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks]

section Realization

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local instance orthogonalSplitExpSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a smooth matrix homomorphism identifies the infinitesimal Cartan
directions and the Cartan contains their exponentials, its image meets
every paired upper-right direction.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalSplitCartan_realized_toBlocks₁₂
    (e : J ↪ T) (A : Subgroup G) (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f)
    (hA : ∀ H : a, lieGroupExp (I := I) (H : GroupLieAlgebra I G) ∈ A)
    (hd : ∀ x : J → ℝ, ∃ H : a,
      matrixGroupLieDifferential f hf (H : GroupLieAlgebra I G) = L[e,x])
    (b : J → ℝ) :
    ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e b := by
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  obtain ⟨x, hx⟩ := exists_exp_orthogonalSplitCartanDirection_toBlocks₁₂ e b
  obtain ⟨H, hH⟩ := hd x
  refine ⟨⟨lieGroupExp (I := I) (H : GroupLieAlgebra I G), hA H⟩, ?_⟩
  have h : (f (lieGroupExp (I := I) (H : GroupLieAlgebra I G)) : M) = NormedSpace.exp L[e,x] := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp, ← hH]
    rfl
  rw [h]
  exact hx

end Realization

end Langlands.RealCoveringGroups
