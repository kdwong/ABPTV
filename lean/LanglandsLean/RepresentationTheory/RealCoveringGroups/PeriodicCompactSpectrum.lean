import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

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
/-- The derivative of a finite-dimensional orbit along a curve through
the identity, expressed in any finite-dimensional normed coordinates.

Blueprint: unitary_shimura.periodic_compact_spectrum
-/
theorem orbit_hasDerivAt_zero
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

set_option backward.isDefEq.respectTransparency false in
/-- A linear intertwining identity along two smooth curves through the
identity intertwines their imaginary orbit differentials.

Blueprint: unitary_shimura.periodic_compact_spectrum
-/
theorem imaginaryFiniteRepresentationDifferential_intertwines_of_curves
    {E' H' L W : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [Group L] [TopologicalSpace L] [ChartedSpace H' L]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) hW σ)
    (γ : ℝ → K) (η : ℝ → L) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hη : ContMDiff 𝓘(ℝ, ℝ) J ∞ η) (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (F : V →ₗ[ℂ] W) (h : ∀ t v, F (ρ (γ t) v) = σ (η t) (F v)) (v : V) :
    F (imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ hγ₀) v) =
      imaginaryFiniteRepresentationDifferential hW σ hσ (rootCompactGenerator η hη₀) (F v) := by
  let := hV
  let := hW
  let e := (Module.finBasis ℂ V).equivFun
  let f := (Module.finBasis ℂ W).equivFun
  let A := (((f.toLinearMap.comp F).comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have hd := A.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt_zero hV ρ hρ e γ hγ hγ₀ v)
  have he := orbit_hasDerivAt_zero hW σ hσ f η hη hη₀ (F v)
  have hc : (A : _ → _) ∘ (fun t ↦ e (ρ (γ t) v)) = fun t ↦ f (σ (η t) (F v)) := by
    funext t
    simpa [A] using congrArg f (h t v)
  rw [hc] at hd
  simp only [imaginaryFiniteRepresentationDifferential_apply, map_smul]
  apply congrArg (fun w : W ↦ Complex.I • w)
  apply f.injective
  simpa [A] using hd.unique he


set_option backward.isDefEq.respectTransparency false in
private theorem orbit_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Module.Finite ℂ F]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : V ≃ₗ[ℂ] F) (γ : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ e (ρ (γ s) v))
      (e (ρ (γ t) (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0)))) t := by
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let L : F →L[ℝ] F :=
    (((e.toLinearMap.comp (ρ (γ t))).comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have hL : (fun s ↦ L (e (ρ (γ s) v))) = fun s ↦ e (ρ (γ (t + s)) v) := by
    funext s
    simp [L, hmul, map_mul, Module.End.mul_apply]
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt_zero hV ρ hρ e γ hs h0 v)
  change HasDerivAt (fun s ↦ L (e (ρ (γ s) v)))
    (L (e (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0)))) 0 at h
  rw [hL] at h
  have h' : HasDerivAt (fun s ↦ e (ρ (γ (t + s)) v))
      (L (e (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0)))) (t - t) := by
    simpa using h
  simpa [L] using h'.comp_sub_const t t

/-- If a smooth curve through the identity acts trivially, its actual
representation differential is zero. -/
theorem finiteRepresentationDifferential_eq_zero_of_trivial_curve
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hγ : ∀ t, ρ (γ t) = 1) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) = 0 := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  ext v
  have hd := orbit_hasDerivAt_zero hV ρ hρ e γ hs h0 v
  have hc : (fun t ↦ e (ρ (γ t) v)) = fun _ ↦ e v := by
    funext t
    rw [hγ, Module.End.one_apply]
  rw [hc] at hd
  apply e.injective
  simpa using hd.unique (hasDerivAt_const (x := (0 : ℝ)) (e v))

set_option backward.isDefEq.respectTransparency false in
/-- An intertwining identity along two curves through the identity
differentiates to an intertwining identity of their orbit differentials.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem finiteRepresentationDifferential_mul_of_curve_intertwines
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ η : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1) (A : Module.End ℂ V)
    (h : ∀ t, ρ (η t) * A = A * ρ (γ t)) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) η hη₀) * A =
      A * finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ hγ₀) := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let L : F →L[ℝ] F :=
    (((e.toLinearMap.comp A).comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  ext v
  have hg := L.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt_zero hV ρ hρ e γ hγ hγ₀ v)
  have he := orbit_hasDerivAt_zero hV ρ hρ e η hη hη₀ (A v)
  change HasDerivAt (fun t ↦ L (e (ρ (γ t) v)))
    (L (e (finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ hγ₀)))) 0 at hg
  have hf : (fun t ↦ L (e (ρ (γ t) v))) = fun t ↦ e (ρ (η t) (A v)) := by
    funext t
    have ht := DFunLike.congr_fun (h t) v
    change ρ (η t) (A v) = A (ρ (γ t) v) at ht
    simpa [L] using (congrArg e ht).symm
  rw [hf] at hg
  apply e.injective
  simpa [L, Module.End.mul_apply] using he.unique hg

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
  have hd : ∀ s, HasDerivAt f (b • f s) s := by
    intro s
    simpa only [f, hv, map_smul] using orbit_hasDerivAt hV ρ hρ e γ hs h0 hmul v s
  apply e.injective
  simpa [f, h0] using constant_of_linear_ode f b hd t


/-- A vector of infinitesimal eigenvalue `b` evolves under the one-parameter
subgroup by the scalar exponential `exp (b * t)`. -/
theorem oneParameter_apply_of_eigenvector
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (v : V) (b : ℂ)
    (hv : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0) = b • v)
    (t : ℝ) :
    ρ (γ t) v = Complex.exp (b * (t : ℂ)) • v := by
  have he := orbit_eigenvector_evolution hV ρ hρ γ hs h0 hmul v b hv t
  calc
    _ = Complex.exp (b * (t : ℂ)) •
        (Complex.exp (-b * (t : ℂ)) • ρ (γ t) v) := by
      rw [smul_smul, ← Complex.exp_add]
      simp
    _ = _ := congrArg (fun w : V ↦ Complex.exp (b * (t : ℂ)) • w) he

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



private theorem eigenvector_of_generalized_eigenvector_step
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (T : ℝ) (hT : T ≠ 0) (hperiod : γ T = 1)
    (v w : V) (b : ℂ)
    (hv : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0) = b • v)
    (hw : finiteOrbitDerivative hV ρ w (rootCompactGenerator (I := I) γ h0) = b • w + v) :
    v = 0 := by
  by_contra hv0
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let f : ℝ → F := fun t ↦ Complex.exp (-b * (t : ℂ)) • e (ρ (γ t) w)
  have hd (t : ℝ) : HasDerivAt f (e v) t := by
    have hγ := orbit_hasDerivAt hV ρ hρ e γ hs h0 hmul w t
    rw [hw, map_add, map_smul, map_add, map_smul] at hγ
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-b * (x : ℂ)))
        (Complex.exp (-b * (t : ℂ)) * (-b)) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-b)).cexp)
    have h := hexp.fun_smul hγ
    have he := congrArg e (orbit_eigenvector_evolution hV ρ hρ γ hs h0 hmul v b hv t)
    rw [map_smul] at he
    change HasDerivAt f _ t at h
    convert h using 1
    rw [smul_add, smul_smul, he, mul_neg, neg_smul]
    abel
  let g : ℝ → F := f - (fun t : ℝ ↦ t • e v)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    simpa only [g, one_smul, sub_self] using (hd t).sub ((hasDerivAt_id' t).smul_const (e v))
  have heq := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) T 0
  have he := orbit_eigenvector_evolution hV ρ hρ γ hs h0 hmul v b hv T
  rw [hperiod, map_one, Module.End.one_apply] at he
  have hExp : Complex.exp (-b * (T : ℂ)) = 1 :=
    smul_left_injective ℂ hv0 (by simpa using he)
  simp only [g, Pi.sub_apply, f, h0, hperiod, map_one, Module.End.one_apply, hExp,
    one_smul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_smul, sub_zero] at heq
  have hzero : T • e v = 0 := sub_eq_self.mp heq
  have h := (smul_eq_zero.mp hzero).resolve_left hT
  exact hv0 (e.injective (by simpa using h))

/-- For a smooth periodic action, each maximal generalized eigenspace
of its infinitesimal generator is the corresponding eigenspace.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem maxGenEigenspace_finiteRepresentationDifferential_eq_eigenspace_of_period
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (T : ℝ) (hT : T ≠ 0) (hperiod : γ T = 1) (b : ℂ) :
    let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
    D.maxGenEigenspace b = D.eigenspace b := by
  let := hV
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  change D.maxGenEigenspace b = D.eigenspace b
  have hgeneralized (n : ℕ) : D.genEigenspace b n ≤ D.eigenspace b := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro w hw
      let L : Module.End ℂ V := D - b • 1
      have hw' : ((L ^ (n + 1)) : Module.End ℂ V) w = 0 := by
        simpa only [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] using hw
      have hlw : L w ∈ D.genEigenspace b n := by
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
        simpa only [pow_succ, Module.End.mul_apply] using hw'
      have hDlw := Module.End.mem_eigenspace_iff.mp (ih hlw)
      have hDw : D w = b • w + L w := by
        change D w = b • w + (D w - b • w)
        abel
      have hz := eigenvector_of_generalized_eigenvector_step hV ρ hρ γ hs h0 hmul
        T hT hperiod (L w) w b hDlw hDw
      exact Module.End.mem_eigenspace_iff.mpr (by simpa only [hz, add_zero] using hDw)
  apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
  rw [← D.iSup_genEigenspace_eq b]
  exact iSup_le hgeneralized

/-- The infinitesimal generator of a smooth periodic action on a finite-dimensional
complex vector space is spanned by its eigenspaces.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (T : ℝ) (hT : T ≠ 0) (hperiod : γ T = 1) :
    ⨆ b : ℂ, (finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).eigenspace b = ⊤ := by
  let := hV
  simp_rw [← maxGenEigenspace_finiteRepresentationDifferential_eq_eigenspace_of_period
    hV ρ hρ γ hs h0 hmul T hT hperiod]
  exact Module.End.iSup_maxGenEigenspace_eq_top _

end Langlands.RealCoveringGroups
