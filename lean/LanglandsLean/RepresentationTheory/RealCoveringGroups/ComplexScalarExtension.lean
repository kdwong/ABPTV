import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Coordinates of a vector in a complexification -/

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Every vector in the complexification is a sum of a real and a purely imaginary vector. -/
theorem exists_one_tmul_add_I_tmul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (z : ℂ ⊗[ℝ] F) : ∃ u v : F, z = 1 ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z u =>
      refine ⟨z.re • u, z.im • u, ?_⟩
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      simp [Algebra.smul_def, Complex.re_add_im]
  | add z w hz hw =>
      obtain ⟨u, v, rfl⟩ := hz
      obtain ⟨u', v', rfl⟩ := hw
      exact ⟨u + u', v + v', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
        add_add_add_comm]⟩

end Langlands.RealCoveringGroups
