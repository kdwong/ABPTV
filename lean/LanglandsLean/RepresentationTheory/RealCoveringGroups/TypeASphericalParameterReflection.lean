import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCasimirAction

/-! # Reflection of the real scalar inducing parameter in type A -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

private theorem parameter_basis_value (lam : J → ℝ) (i : J) :
    typeAMatrixParameter lam (Pi.single i 1) = (lam i : ℂ) := by
  simp [typeAMatrixParameter, Pi.single_apply, mul_ite]

/-- Evaluation at the coordinate coroot gives the difference of the
two real inducing coordinates.

Blueprint: unitary_shimura.type_a_parameter_coordinate_reflection
-/
theorem typeAMatrixParameter_coroot (lam : J → ℝ) (i j : J) :
    typeAMatrixParameter lam (Pi.single i 1 - Pi.single j 1) =
      ((lam i - lam j : ℝ) : ℂ) := by
  rw [map_sub, parameter_basis_value, parameter_basis_value, Complex.ofReal_sub]

/-- The parameter obtained by the rank-one reflection is the parameter
with the two inducing coordinates interchanged.

Blueprint: unitary_shimura.type_a_parameter_coordinate_reflection
-/
theorem typeAMatrixParameter_coordinateReflection (lam : J → ℝ) (i j : J) (hij : i ≠ j) :
    typeAMatrixParameter lam -
      typeAMatrixParameter lam (Pi.single i 1 - Pi.single j 1) •
        (Algebra.linearMap ℝ ℂ).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) i -
            LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j) =
      typeAMatrixParameter (lam ∘ Equiv.swap i j) := by
  apply (Pi.basisFun ℝ J).ext
  intro k
  rw [Pi.basisFun_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Algebra.linearMap_apply, parameter_basis_value,
    typeAMatrixParameter_coroot, smul_eq_mul, Function.comp_apply]
  by_cases hi : k = i
  · subst k
    simp [hij.symm]
  · by_cases hj : k = j
    · subst k
      simp [hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj, Ne.symm hi, Ne.symm hj]

end Langlands.RealCoveringGroups
