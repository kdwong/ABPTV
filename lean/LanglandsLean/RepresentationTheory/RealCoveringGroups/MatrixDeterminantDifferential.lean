import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
# The differential of the original determinant

The existing row-alternating determinant is used as a continuous
multilinear map. Its derivative at the identity is evaluated by the
existing row-replacement identity and equals the original trace.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {n : Type*} [Fintype n] [DecidableEq n]

section

variable {𝕜 : Type*} [RCLike 𝕜] [CompleteSpace 𝕜]

private theorem det_updateRow_one_eq (i : n) (v : n → 𝕜) :
    (Matrix.updateRow (1 : Matrix n n 𝕜) i v).det = v i := by
  have hv : (∑ j : n, v j • (1 : Matrix n n 𝕜) j) = v := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp
  have h := Matrix.det_updateRow_sum (1 : Matrix n n 𝕜) i v
  rw [hv, Matrix.det_one, smul_eq_mul, mul_one] at h
  exact h

private def continuousRowDeterminant :
    ContinuousMultilinearMap 𝕜 (fun _ : n ↦ n → 𝕜) 𝕜 := {
  Matrix.detRowAlternating.toMultilinearMap with
  cont := continuous_id.matrix_det }

set_option backward.isDefEq.respectTransparency false in
/-- Over the real or complex field the differential of the determinant at the identity is the trace. -/
theorem hasFDerivAt_det_one_of_rclike :
    HasFDerivAt (Matrix.det : Matrix n n 𝕜 → 𝕜)
      (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap (1 : Matrix n n 𝕜) := by
  let D := continuousRowDeterminant (n := n) (𝕜 := 𝕜)
  let toRows : Matrix n n 𝕜 →L[𝕜] (n → n → 𝕜) :=
    (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] (n → n → 𝕜)).toContinuousLinearMap
  have hD : (D.linearDeriv (toRows (1 : Matrix n n 𝕜))).comp toRows =
      (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap := by
    ext X
    change D.linearDeriv (toRows (1 : Matrix n n 𝕜)) (toRows X) = Matrix.trace X
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    change (∑ i : n, (Matrix.updateRow (1 : Matrix n n 𝕜) i (X i)).det) = Matrix.trace X
    simp_rw [det_updateRow_one_eq]
    rfl
  rw [← hD]
  exact (D.hasFDerivAt _).comp _ toRows.hasFDerivAt

end

/-- The original complex determinant is smooth in the matrix entries.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem contDiff_matrix_det : ContDiff ℂ ∞ (Matrix.det : Matrix n n ℂ → ℂ) := by
  let toRows : Matrix n n ℂ →L[ℂ] (n → n → ℂ) :=
    (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] (n → n → ℂ)).toContinuousLinearMap
  exact (continuousRowDeterminant (n := n) (𝕜 := ℂ)).contDiff.comp toRows.contDiff

set_option backward.isDefEq.respectTransparency false in
/-- The differential at the identity of the original determinant is the
original trace, including for zero-dimensional matrices.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasFDerivAt_matrix_det_one :
    HasFDerivAt (Matrix.det : Matrix n n ℂ → ℂ)
      (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap (1 : Matrix n n ℂ) := by
  exact hasFDerivAt_det_one_of_rclike

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the original determinant along a real matrix curve
through the identity gives the trace of its original tangent matrix.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_matrix_det_of_one
    (f : ℝ → Matrix n n ℂ) (A : Matrix n n ℂ)
    (h0 : f 0 = 1) (hf : HasDerivAt f A 0) :
    HasDerivAt (fun t ↦ (f t).det) (Matrix.trace A) 0 := by
  have hd := (hasFDerivAt_matrix_det_one (n := n)).restrictScalars ℝ
  rw [← h0] at hd
  have h := hd.comp_hasDerivAt 0 hf
  change HasDerivAt (fun t : ℝ ↦ (f t).det) (Matrix.trace A) 0 at h
  exact h

end Langlands.RealCoveringGroups
