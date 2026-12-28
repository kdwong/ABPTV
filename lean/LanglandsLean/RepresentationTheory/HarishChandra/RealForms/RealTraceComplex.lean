import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Traces on the real restriction and the real dual -/

noncomputable section

open Module LinearMap

namespace Langlands.HarishChandra.Casimir

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 920000 in
/-- The trace on the underlying real space is twice the real part of the complex trace.

Blueprint: harish_chandra.real_trace_complex
-/
theorem real_trace_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) : trace ℝ V (T.restrictScalars ℝ) = 2 * (trace ℂ V T).re := by
  let b := Module.finBasis ℂ V
  rw [trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b),trace_eq_matrix_trace ℂ b,
    Matrix.trace,Matrix.trace,← Finset.univ_product_univ,Finset.sum_product,Fin.sum_univ_two]
  simp only [Matrix.diag,toMatrix_apply,restrictScalars_apply,Basis.smulTower_apply,
    Basis.smulTower_repr,map_smul,Finsupp.smul_apply,smul_eq_mul,Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,zero_add,Complex.re_sum,two_mul]

/-- Transposing a real linear operator preserves its second trace moment.

Blueprint: harish_chandra.real_trace_complex
-/
theorem dual_square_trace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : V →ₗ[ℝ] V) :
    trace ℝ (Dual ℝ V) (D.dualMap * D.dualMap) = trace ℝ V (D * D) := by
  let b := Module.finBasis ℝ V
  rw [trace_eq_matrix_trace ℝ b.dualBasis,trace_eq_matrix_trace ℝ b,Matrix.trace,Matrix.trace]
  simp only [Matrix.diag,toMatrix_apply,Basis.dualBasis_repr,End.mul_apply,dualMap_apply,
    Basis.dualBasis_apply]

end Langlands.HarishChandra.Casimir
