import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootPlaneInclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalShortRootPlaneInclusion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Split Cartan weights of the orthogonal upper root tangents -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

private theorem mul_sub_mul_of_unipotent_scaling {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (A U : ℝ → R) (H E : R) (c : ℝ)
    (hA₀ : A 0 = 1) (hA : HasDerivAt A H 0) (hU : HasDerivAt U E 0)
    (h : ∀ t s, A t * U s = U (Real.exp (c * t) * s) * A t) :
    H * E - E * H = c • E := by
  have hfirst (t : ℝ) : A t * E = (Real.exp (c * t) • E) * A t := by
    let k := Real.exp (c * t)
    have hk : HasDerivAt (fun s : ℝ ↦ k * s) k 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul k
    have hUk : HasDerivAt (fun s : ℝ ↦ U (k * s)) (k • E) 0 :=
      hU.scomp_of_eq (0 : ℝ) hk (by simp)
    have hr : HasDerivAt (fun s : ℝ ↦ U (k * s) * A t) ((k • E) * A t) 0 :=
      hUk.mul_const (A t)
    have hl := hU.const_mul (A t)
    rw [show (fun s ↦ A t * U s) = (fun s ↦ U (k * s) * A t) from funext (h t)] at hl
    exact hl.unique hr
  have hc : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) c 0 := by
    simpa only [mul_one, mul_zero, Real.exp_zero, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).const_mul c).exp
  have hright : HasDerivAt (fun t : ℝ ↦ (Real.exp (c * t) • E) * A t)
      (c • E + E * H) 0 := by
    have hmul := (hc.smul_const E).mul hA
    change HasDerivAt (fun t : ℝ ↦ (Real.exp (c * t) • E) * A t) _ 0 at hmul
    simpa only [hA₀, mul_one, mul_zero, Real.exp_zero, one_smul] using hmul
  have hleft := hA.mul_const E
  rw [show (fun t ↦ A t * E) = (fun t ↦ (Real.exp (c * t) • E) * A t) from funext hfirst] at hleft
  rw [hleft.unique hright, add_sub_cancel_right]

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

local notation "M" => Matrix (P ⊕ Q) (P ⊕ Q) ℝ

/-- The curve in the paired split Cartan in direction $x$. Its two
hyperbolic entries at the pair indexed by $j$ are
$\cosh(tx_j)$ and $\sinh(tx_j)$.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalSplitCartanCurve (e : Q ↪ P) (x : Q → ℝ) (t : ℝ) : M :=
  orthogonalSplitCartanMatrix e (fun j ↦ Real.cosh (t * x j)) (fun j ↦ Real.sinh (t * x j))

private theorem orthogonalSplitCartanCurve_zero (e : Q ↪ P) (x : Q → ℝ) :
    orthogonalSplitCartanCurve e x 0 = 1 := by
  simp [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, Function.extend_const,
    orthogonalProductSplitDiagonal]
  exact Matrix.fromBlocks_one

/-- The tangent to a paired split Cartan curve has the corresponding
off-diagonal blocks and zero diagonal blocks.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem hasDerivAt_orthogonalSplitCartanCurve_zero (e : Q ↪ P) (x : Q → ℝ) :
    HasDerivAt (orthogonalSplitCartanCurve e x)
      (Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
        (orthogonalProductSplitDiagonal e x)ᵀ 0) 0 := by
  let H : M := Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
    (orthogonalProductSplitDiagonal e x)ᵀ 0
  let L : ((P ⊕ Q) → (P ⊕ Q) → ℝ) →L[ℝ] M :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hcosh (j : Q) : HasDerivAt (fun t : ℝ ↦ Real.cosh (t * x j)) 0 0 := by
    simpa only [Function.comp_def, zero_mul, one_mul, Real.sinh_zero] using
      (Real.hasDerivAt_cosh (0 * x j)).comp 0 ((hasDerivAt_id' 0).mul_const (x j))
  have hsinh (j : Q) : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * x j)) (x j) 0 := by
    simpa only [Function.comp_def, zero_mul, one_mul, Real.cosh_zero] using
      (Real.hasDerivAt_sinh (0 * x j)).comp 0 ((hasDerivAt_id' 0).mul_const (x j))
  have hf : HasDerivAt (fun t i j ↦ orthogonalSplitCartanCurve e x t i j) (fun i j ↦ H i j) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    rcases i with i | i <;> rcases j with j | j
    · simp only [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, H,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst j
        simp only [if_true]
        by_cases hi : ∃ k, e k = i
        · obtain ⟨k, rfl⟩ := hi
          simpa only [e.injective.extend_apply] using hcosh k
        · simpa only [Function.extend_apply' _ _ _ hi] using
            (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      · simpa only [if_neg hij] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simp only [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, H,
        Matrix.fromBlocks_apply₁₂, orthogonalProductSplitDiagonal, Matrix.of_apply]
      by_cases h : i = e j
      · simpa only [if_pos h] using hsinh j
      · simpa only [if_neg h] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simp only [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, H,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, orthogonalProductSplitDiagonal, Matrix.of_apply]
      by_cases h : j = e i
      · simpa only [if_pos h] using hsinh i
      · simpa only [if_neg h] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simp only [orthogonalSplitCartanCurve, orthogonalSplitCartanMatrix_blocks, H,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · simpa only [if_pos h] using hcosh i
      · simpa only [if_neg h] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact L.hasFDerivAt.comp_hasDerivAt 0 hf

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- The tangent to the upper unipotent curve of an ambient long root
is a simultaneous eigenvector, if nonzero, for the adjoint action
of the split Cartan, with its indicated sum or difference weight.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_tangent_weight
    (sumRoot : Bool) (p : Fin 2 ⊕ U ≃ P) (q : Fin 2 ⊕ V ≃ Q) (e : Q ↪ P) (k : V ↪ U)
    (ha : ∀ j, p (.inl j) = e (q (.inl j))) (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (x : Q → ℝ) (E : M)
    (hE : HasDerivAt (fun t ↦ (orthogonalLongRootPlaneInclusion sumRoot p q (sl2Unipotent t)).val) E 0) :
    let H := Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
      (orthogonalProductSplitDiagonal e x)ᵀ 0
    H * E - E * H =
      (if sumRoot then x (q (.inl 0)) + x (q (.inl 1)) else x (q (.inl 0)) - x (q (.inl 1))) • E := by
  intro H
  apply mul_sub_mul_of_unipotent_scaling (orthogonalSplitCartanCurve e x) _ H E _
    (orthogonalSplitCartanCurve_zero e x) (hasDerivAt_orthogonalSplitCartanCurve_zero e x) hE
  intro t u
  cases sumRoot
  · have hpar : (x (q (.inl 0)) - x (q (.inl 1))) * t =
        t * x (q (.inl 0)) - t * x (q (.inl 1)) := by ring
    simpa only [orthogonalSplitCartanCurve, Function.comp_def, Bool.false_eq_true, if_false, hpar] using
      orthogonalLongRootPlaneInclusion_cartan_mul_unipotent false p q e k ha hk (fun j ↦ t * x j) u
  · have hpar : (x (q (.inl 0)) + x (q (.inl 1))) * t =
        t * x (q (.inl 0)) + t * x (q (.inl 1)) := by ring
    simpa only [orthogonalSplitCartanCurve, Function.comp_def, if_true, hpar] using
      orthogonalLongRootPlaneInclusion_cartan_mul_unipotent true p q e k ha hk (fun j ↦ t * x j) u

/-- The tangent to the upper unipotent curve of an ambient short root
has split Cartan weight given by the paired coordinate.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_tangent_weight
    (p : Fin 2 ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) (e : Q ↪ P) (k : V ↪ U)
    (ha : p (.inl 1) = e (q (.inl ()))) (hk : ∀ j, p (.inr (k j)) = e (q (.inr j)))
    (x : Q → ℝ) (E : M)
    (hE : HasDerivAt (fun t ↦ (orthogonalShortRootPlaneInclusion p q (sl2Unipotent t)).val) E 0) :
    let H := Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e x)
      (orthogonalProductSplitDiagonal e x)ᵀ 0
    H * E - E * H = x (q (.inl ())) • E := by
  intro H
  apply mul_sub_mul_of_unipotent_scaling (orthogonalSplitCartanCurve e x) _ H E _
    (orthogonalSplitCartanCurve_zero e x) (hasDerivAt_orthogonalSplitCartanCurve_zero e x) hE
  intro t u
  simpa only [orthogonalSplitCartanCurve, Function.comp_def, mul_comm (x (q (.inl ()))) t] using
    orthogonalShortRootPlaneInclusion_cartan_mul_unipotent p q e k ha hk (fun j ↦ t * x j) u

end Langlands.RealCoveringGroups
