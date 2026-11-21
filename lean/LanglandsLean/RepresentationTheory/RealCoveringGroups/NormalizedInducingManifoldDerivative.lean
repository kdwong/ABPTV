import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactParameterDerivative
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Affine parameter dependence of the actual inducing manifold differential

Differentiate on the original manifold at the original point and tangent
vector. The original logarithm vanishes at that point. No curve or
replacement tangent space is introduced.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- At a zero of the original logarithm the normalized inducing
manifold differential has the exact affine parameter formula.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalized_exponential_mfderiv_affine
    {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (η «λ» : A →ₗ[ℝ] ℂ) (h : G → A) (F : G → ℂ) (x : G)
    (hh : MDifferentiableAt I 𝓘(ℝ, A) h x)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F x) (hzero : h x = 0)
    (Y : TangentSpace I x) (z : ℂ) :
    mvfderiv I (fun g ↦ Complex.exp ((η + z • «λ») (h g)) * F g) x Y =
      mvfderiv I F x Y +
        (η (mvfderiv I h x Y) + z * «λ» (mvfderiv I h x Y)) * F x := by
  let L := (η + z • «λ»).toContinuousLinearMap
  have hL : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun g ↦ (η + z • «λ») (h g)) x
      (L.comp (mfderiv I 𝓘(ℝ, A) h x)) :=
    L.hasFDerivAt.hasMFDerivAt.comp x hh.hasMFDerivAt
  have he :=
    ((Complex.hasStrictFDerivAt_exp_real ((η + z • «λ») (h x))).hasFDerivAt.hasMFDerivAt).comp x hL
  have hep : HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun g ↦ Complex.exp ((η + z • «λ») (h g))) x
      (L.comp (mfderiv I 𝓘(ℝ, A) h x)) := by
    simp only [hzero, map_zero, Complex.exp_zero, one_smul] at he
    change HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun g ↦ Complex.exp ((η + z • «λ») (h g))) x
      ((ContinuousLinearMap.id ℝ ℂ).comp (L.comp (mfderiv I 𝓘(ℝ, A) h x))) at he
    rw [ContinuousLinearMap.id_comp] at he
    exact he
  have hp := hep.mul hF.hasMFDerivAt
  have hpY := DFunLike.congr_fun hp.mfderiv Y
  have hpC := congrArg
    (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (Complex.exp ((η + z • «λ») (h x)) * F x)) hpY
  change mvfderiv I (fun g ↦ Complex.exp ((η + z • «λ») (h g)) * F g) x Y =
    Complex.exp ((η + z • «λ») (h x)) * mvfderiv I F x Y +
      F x * L (mvfderiv I h x Y) at hpC
  have hLv (v : A) : L v = η v + z * «λ» v := by
    change (η + z • «λ») v = _
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hLv, hzero, map_zero, Complex.exp_zero, one_mul] at hpC
  simpa only [mul_comm (F x)] using hpC

set_option backward.isDefEq.respectTransparency false in
/-- The full parameter differential is the parameter-zero differential
plus z times the difference of the parameter-one and parameter-zero
differentials, on the same original functions and tangent vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalized_exponential_mfderiv_three_parameters
    {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (η «λ» : A →ₗ[ℝ] ℂ) (h : G → A) (F : G → ℂ) (x : G)
    (hh : MDifferentiableAt I 𝓘(ℝ, A) h x)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F x) (hzero : h x = 0)
    (Y : TangentSpace I x) (z : ℂ) :
    mvfderiv I (fun g ↦ Complex.exp ((η + z • «λ») (h g)) * F g) x Y =
      mvfderiv I (fun g ↦ Complex.exp (η (h g)) * F g) x Y +
      z * (mvfderiv I (fun g ↦ Complex.exp ((η + «λ») (h g)) * F g) x Y -
        mvfderiv I (fun g ↦ Complex.exp (η (h g)) * F g) x Y) := by
  have hz := normalized_exponential_mfderiv_affine I η «λ» h F x hh hF hzero Y z
  have h₀ := normalized_exponential_mfderiv_affine I η «λ» h F x hh hF hzero Y 0
  have h₁ := normalized_exponential_mfderiv_affine I η «λ» h F x hh hF hzero Y 1
  simp only [zero_smul, add_zero, zero_mul, one_smul, one_mul] at h₀ h₁
  rw [hz, h₀, h₁]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Affine dependence of the normalized exponential differential holds
with values in a finite-dimensional inducing representation space.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem normalized_exponential_mvfderiv_three_parameters_vector
    {E H G A V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (η η₁ : A →ₗ[ℝ] ℂ) (h : G → A) (F : G → V) (x : G)
    (hh : MDifferentiableAt I 𝓘(ℝ, A) h x)
    (hF : MDifferentiableAt I 𝓘(ℝ, V) F x) (hzero : h x = 0)
    (Y : TangentSpace I x) (z : ℂ) :
    mvfderiv I (fun g ↦ Complex.exp ((η + z • η₁) (h g)) • F g) x Y =
      mvfderiv I (fun g ↦ Complex.exp (η (h g)) • F g) x Y +
      z • (mvfderiv I (fun g ↦ Complex.exp ((η + η₁) (h g)) • F g) x Y -
        mvfderiv I (fun g ↦ Complex.exp (η (h g)) • F g) x Y) := by
  let b := Module.finBasis ℂ V
  apply b.repr.injective
  ext j
  let l : V →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
  let U (ν : A →ₗ[ℝ] ℂ) : G → V := fun g ↦ Complex.exp (ν (h g)) • F g
  have hU (ν : A →ₗ[ℝ] ℂ) : MDifferentiableAt I 𝓘(ℝ, V) (U ν) x := by
    have he : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun g ↦ Complex.exp (ν (h g))) x :=
      ((Complex.hasStrictFDerivAt_exp_real (ν (h x))).hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp
        x (ν.toContinuousLinearMap.mdifferentiableAt.comp x hh)
    have hs : ContDiff ℝ 1 (fun p : ℂ × V ↦ p.1 • p.2) := contDiff_smul
    have hp : MDifferentiableAt I 𝓘(ℝ, ℂ × V)
        (fun g ↦ (Complex.exp (ν (h g)), F g)) x :=
      (mdifferentiableAt_prod_module_iff _).2 ⟨he, hF⟩
    exact ((hs.differentiable (by simp) _).mdifferentiableAt).comp x hp
  have hcoord (ν : A →ₗ[ℝ] ℂ) :
      l (mvfderiv I (U ν) x Y) =
        mvfderiv I (fun g ↦ Complex.exp (ν (h g)) * l (F g)) x Y := by
    have hd := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (l.restrictScalars ℝ).differentiableAt (hU ν) Y
    rw [ContinuousLinearMap.fderiv] at hd
    have heq : (⇑(l.restrictScalars ℝ) ∘ U ν) =
        (fun g ↦ Complex.exp (ν (h g)) * l (F g)) := by
      funext g
      exact l.map_smul _ _
    rw [heq] at hd
    exact hd.symm
  change l (mvfderiv I (U (η + z • η₁)) x Y) =
    l (mvfderiv I (U η) x Y +
      z • (mvfderiv I (U (η + η₁)) x Y - mvfderiv I (U η) x Y))
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hcoord]
  exact normalized_exponential_mfderiv_three_parameters I η η₁ h (l ∘ F) x hh
    ((l.restrictScalars ℝ).mdifferentiableAt.comp x hF) hzero Y z

end Langlands.RealCoveringGroups
