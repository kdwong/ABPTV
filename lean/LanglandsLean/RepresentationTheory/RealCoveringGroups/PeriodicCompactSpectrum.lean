import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectra of periodic one-parameter subgroups

The home node is `unitary_shimura.periodic_compact_spectrum`, in
`RepresentationTheory.RealCoveringGroups`.

The orbit differential is the existing `finiteOrbitDerivative`, and the
compact tangent vector is the actual `rootCompactGenerator` of the given
smooth curve. The subgroup law gives the actual orbit equation. The
complex exponential integrating factor is proved constant, rather than
assuming a representation exponentiation identity.

## Conversion glossary

The existing finite-basis linear equivalence identifies the given finite
complex vector space with its normed coordinate space only inside proofs.
`finiteOrbitDerivative_map` compares the actual differential in those
coordinates. No topology or separate infinitesimal action is imposed on
the original representation space. Integer eigenvalues mean an integer
cast into the complex field; half-integral eigenvalues have the form n/2.

The period is an explicit hypothesis. This file does not construct any
rank-one covering map or prove the normalized root-rotation periods.
-/
noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups
variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
private theorem orbit_hasDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Module.Finite ℂ F]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : V ≃ₗ[ℂ] F) (γ : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1) (v : V) :
    HasDerivAt (fun t ↦ e (ρ (γ t) v))
      (e (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0))) 0 := by
  have ho := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v
  have hd := (ho.comp hs).mdifferentiableAt (x := 0) (by simp)
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, F)) (0 : ℝ)
    (ho.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have he : fderiv ℝ (fun t ↦ e (ρ (γ t) v)) 0 1 =
      e (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0)) := by
    rw [finiteOrbitDerivative_map hV ρ e hρ, rootCompactGenerator_eq_mfderiv]
    rw [← mfderiv_eq_fderiv]
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ((fun k ↦ e (ρ k v)) ∘ γ) 0) 1 = _
    rw [hc, h0]
    rfl
  exact he ▸ hd.differentiableAt.hasDerivAt

private theorem constant_of_linear_ode
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (f : ℝ → F) (b : ℂ)
    (hd : ∀ t, HasDerivAt f (b • f t) t) (t : ℝ) :
    Complex.exp (-b * (t : ℂ)) • f t = f 0 := by
  let g : ℝ → F := fun s ↦ Complex.exp (-b * (s : ℂ)) • f s
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-b * (x : ℂ)))
        (Complex.exp (-b * (s : ℂ)) * (-b)) s := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-b)).cexp)
    simpa [g, smul_smul, ← add_smul] using hexp.fun_smul (hd s)
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simpa [g] using heq

set_option backward.isDefEq.respectTransparency false in
private theorem orbit_eigenvector_evolution
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (v : V) (b : ℂ)
    (hv : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0) = b • v)
    (t : ℝ) :
    Complex.exp (-b * (t : ℂ)) • ρ (γ t) v = v := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let f : ℝ → F := fun s ↦ e (ρ (γ s) v)
  have hzero : HasDerivAt f (b • e v) 0 := by
    simpa only [hv, map_smul] using orbit_hasDerivAt_zero hV ρ hρ e γ hs h0 v
  have hd : ∀ s, HasDerivAt f (b • f s) s := by
    intro s
    let L : F →L[ℝ] F :=
      (((e.toLinearMap.comp (ρ (γ s))).comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
    have hL : (fun x ↦ L (f x)) = fun x ↦ f (s + x) := by
      funext x
      simp [L, f, hmul, map_mul, Module.End.mul_apply]
    have hval : L (b • e v) = b • f s := by
      simp [L, f]
    have ht := L.hasFDerivAt.comp_hasDerivAt 0 hzero
    change HasDerivAt (fun x ↦ L (f x)) (L (b • e v)) 0 at ht
    rw [hL, hval] at ht
    have ht' : HasDerivAt (fun x ↦ f (s + x)) (b • f s) (s - s) := by
      simpa using ht
    simpa using ht'.comp_sub_const s s
  apply e.injective
  simpa [f, h0] using constant_of_linear_ode f b hd t

/-- A positive actual period forces every eigenvalue of the actual imaginary differential to be an integral multiple of 2 pi divided by the period.

Blueprint: unitary_shimura.periodic_compact_spectrum
-/
theorem periodic_imaginary_differential_eigenvalue
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (T : ℝ) (hT : 0 < T) (hperiod : γ T = 1) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) :
    ∃ n : ℤ, z = (2 * (Real.pi : ℂ) * n) / (T : ℂ) := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he := hv.apply_eq_smul
  simp only [imaginaryFiniteRepresentationDifferential_apply] at he
  have hd : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0) =
      (-Complex.I * z) • v := by
    calc
      _ = (-Complex.I) • (Complex.I • finiteOrbitDerivative hV ρ v
          (rootCompactGenerator (I := I) γ h0)) := by simp [smul_smul]
      _ = (-Complex.I) • (z • v) := congrArg (fun w ↦ (-Complex.I) • w) he
      _ = _ := by rw [smul_smul]
  have ht := orbit_eigenvector_evolution hV ρ hρ γ hs h0 hmul v (-Complex.I * z) hd T
  rw [hperiod, map_one, Module.End.one_apply] at ht
  have hexp : Complex.exp (-(-Complex.I * z) * (T : ℂ)) = 1 :=
    smul_left_injective ℂ hv.2 (by simpa using ht)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨n, (eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hT))).mpr ?_⟩
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * (z * (T : ℂ)) = -(-Complex.I * z) * (T : ℂ) := by ring
    _ = n * (2 * (Real.pi : ℂ) * Complex.I) := hn
    _ = Complex.I * (2 * (Real.pi : ℂ) * n) := by ring

/-- An actual period of 2 pi gives integral eigenvalues of the actual imaginary differential.

Blueprint: unitary_shimura.periodic_compact_spectrum
-/
theorem two_pi_period_imaginary_eigenvalue
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (2 * Real.pi) = 1) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) :
    ∃ n : ℤ, z = (n : ℂ) := by
  obtain ⟨n, hn⟩ := periodic_imaginary_differential_eigenvalue hV ρ hρ γ hs h0 hmul
    (2 * Real.pi) (by positivity) hperiod z hz
  refine ⟨n, hn.trans ?_⟩
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- An actual period of 4 pi gives half-integral eigenvalues of the actual imaginary differential.

Blueprint: unitary_shimura.periodic_compact_spectrum
-/
theorem four_pi_period_imaginary_eigenvalue
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) :
    ∃ n : ℤ, z = (n : ℂ) / 2 := by
  obtain ⟨n, hn⟩ := periodic_imaginary_differential_eigenvalue hV ρ hρ γ hs h0 hmul
    (4 * Real.pi) (by positivity) hperiod z hz
  refine ⟨n, hn.trans ?_⟩
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Langlands.RealCoveringGroups
