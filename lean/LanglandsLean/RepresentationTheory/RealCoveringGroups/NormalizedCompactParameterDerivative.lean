import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Parameter dependence of the actual normalized inducing derivative

Keep the same original Cartan logarithm curve and compact-function curve.
The scalar exponential and product rules give the exact affine parameter
formula at the original compact point, where the logarithm is zero.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the actual normalized inducing expression is
affine in the original complex parameter along the original fixed curves.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_normalized_exponential_affine_parameter
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (η «λ» : A →ₗ[ℝ] ℂ) (h : ℝ → A) (F : ℝ → ℂ) (u : A) (b z : ℂ)
    (h₀ : h 0 = 0) (hh : HasDerivAt h u 0) (hF : HasDerivAt F b 0) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((η + z • «λ») (h t)) * F t)
      ((η u + z * «λ» u) * F 0 + b) 0 := by
  let L := (η + z • «λ»).toContinuousLinearMap
  have hL : HasDerivAt (fun t : ℝ ↦ (η + z • «λ») (h t)) ((η + z • «λ») u) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hh
  have hExp := hL.cexp
  have hprod := hExp.mul hF
  change HasDerivAt (fun t : ℝ ↦ Complex.exp ((η + z • «λ») (h t)) * F t)
    ((Complex.exp ((η + z • «λ») (h 0)) * (η + z • «λ») u) * F 0 +
      Complex.exp ((η + z • «λ») (h 0)) * b) 0 at hprod
  simpa only [h₀, map_zero, Complex.exp_zero, one_mul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] using hprod

/-- The actual normalized inducing derivative equals its original
parameter-zero value plus the explicit original linear parameter term.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalized_exponential_parameter_deriv_affine
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (η «λ» : A →ₗ[ℝ] ℂ) (h : ℝ → A) (F : ℝ → ℂ) (u : A) (b z : ℂ)
    (h₀ : h 0 = 0) (hh : HasDerivAt h u 0) (hF : HasDerivAt F b 0) :
    deriv (fun t : ℝ ↦ Complex.exp ((η + z • «λ») (h t)) * F t) 0 =
      deriv (fun t : ℝ ↦ Complex.exp (η (h t)) * F t) 0 + z * «λ» u * F 0 := by
  have hz := (hasDerivAt_normalized_exponential_affine_parameter η «λ» h F u b z h₀ hh hF).deriv
  have hzero :=
    (hasDerivAt_normalized_exponential_affine_parameter η «λ» h F u b 0 h₀ hh hF).deriv
  simp only [zero_smul, add_zero, zero_mul] at hzero
  rw [hz, hzero]
  ring

end Langlands.RealCoveringGroups
