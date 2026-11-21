import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Skew-Hermitian logarithms of unitary matrices

Home node: unitary_shimura.symplectic_orthogonal_complex_action.
-/

namespace Langlands.RealCoveringGroups

open scoped Matrix.Norms.L2Operator

/-- Every finite complex unitary matrix is the exponential of a skew-Hermitian matrix.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem exists_skewHermitian_log_of_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    ∃ L : Matrix ι ι ℂ, star L = -L ∧ NormedSpace.exp L = U := by
  obtain ⟨hnormal, hspec⟩ := unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU
  let f : ℂ → ℂ := fun z ↦ (Complex.arg z : ℂ) * Complex.I
  have hf : ContinuousOn f (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn f
  refine ⟨cfc f U, ?_, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    apply cfc_congr
    intro z _
    simp [f, mul_neg]
  · rw [← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate f U),
      ← cfc_comp Complex.exp f U hnormal Complex.continuous_exp.continuousOn hf]
    calc
      cfc (Complex.exp ∘ f) U = cfc id U := by
        apply cfc_congr
        intro z hz
        have hnorm := CStarRing.norm_of_mem_unitary (hspec hz)
        simpa [Function.comp_def, f, hnorm] using Complex.norm_mul_exp_arg_mul_I z
      _ = U := cfc_id ℂ U hnormal

end Langlands.RealCoveringGroups
