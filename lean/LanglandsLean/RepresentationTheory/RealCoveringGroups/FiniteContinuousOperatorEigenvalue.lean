import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteOperatorAlgebraEigenvalue
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic

/-!
# The eigenvalue of the same original bounded operator

The existing injective forgetful map from continuous operators to linear
operators identifies the original finite-dimensional bounded-operator
algebra with its actual algebra image. Conjugation by that equivalence
identifies their left multiplication maps and traces. The existing
operator-algebra eigenvalue theorem therefore gives an eigenvalue of the
same original operator on the original ambient representation space.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- A derived nonzero multiplication trace in the actual finite bounded
operator subalgebra gives a nonzero eigenvalue of the same original
operator on its original possibly infinite-dimensional normed carrier.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_nonzero_eigenvalue_of_finite_continuous_operator_trace
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (B : Subalgebra ℂ (U →L[ℂ] U)) [Module.Finite ℂ B] (A : B)
    (htrace : LinearMap.trace ℂ B (LinearMap.mul ℂ B A) ≠ 0) :
    ∃ λ : ℂ, λ ≠ 0 ∧ Module.End.HasEigenvalue (A.val.toLinearMap) λ := by
  let φ : B →ₐ[ℂ] Module.End ℂ U := {
    toRingHom := ContinuousLinearMap.toLinearMapRingHom.comp B.val.toRingHom
    commutes' := fun _ ↦ rfl }
  have hφ : Function.Injective φ := by
    intro D E h
    apply Subtype.ext
    apply ContinuousLinearMap.toLinearMap_injective
    exact h
  let C := φ.range
  let e := AlgEquiv.ofInjective φ hφ
  letI : Module.Finite ℂ C :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have hconj : e.toLinearEquiv.conj (LinearMap.mul ℂ B A) =
      LinearMap.mul ℂ C (e A) := by
    ext D
    change e (A * e.symm D) = e A * D
    rw [map_mul, e.apply_symm_apply]
  have htraceC : LinearMap.trace ℂ C (LinearMap.mul ℂ C (e A)) ≠ 0 := by
    rw [← hconj, LinearMap.trace_conj']
    exact htrace
  obtain ⟨λ, hλ, hEigen⟩ :=
    exists_nonzero_eigenvalue_of_operator_algebra_mul_trace_ne_zero C (e A) htraceC
  exact ⟨λ, hλ, hEigen⟩

end Langlands.RealCoveringGroups
