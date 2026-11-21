import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The sum of the bounds on the two periodic tensor factors -/

noncomputable section

open Module Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

private theorem eigenvalue_norm_le_of_eigenbasis {U X : Type*} [AddCommGroup U] [Module ℂ U]
    (D : Module.End ℂ U) (b : Basis X ℂ U) (a : X → ℂ) (c : ℝ)
    (hb : ∀ i, D (b i) = a i • b i) (hc : ∀ i, ‖a i‖ ≤ c)
    (z : ℂ) (hz : D.HasEigenvalue z) : ‖z‖ ≤ c := by
  classical
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! H
    apply hv.2
    apply b.repr.injective
    ext j
    simpa only [map_zero, Finsupp.zero_apply] using H j
  have hD : (b.coord i).comp D = a i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hb, map_smul]
    by_cases h : j = i
    · subst j
      rfl
    · simp [Basis.coord_apply, h]
  have he := congrArg (b.coord i) hv.apply_eq_smul
  change ((b.coord i).comp D) v = _ at he
  rw [hD, LinearMap.smul_apply, map_smul] at he
  have hz' : a i = z := mul_right_cancel₀ hi he
  rw [← hz']
  exact hc i

variable {E H K U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- For a periodic one-parameter subgroup, the bound on the tensor product
is the sum of the bounds on its factors. -/
theorem rotationSpectralNormBound_tprod_of_period
    (ρ : Representation ℂ K U) (τ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (hT : IsSmoothFiniteRepresentation (I := I) inferInstance (ρ.tprod τ))
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hadd : ∀ x y, γ (x + y) = γ x * γ y) (a : ℝ) (ha : a ≠ 0) (hperiod : γ a = 1)
    (c₁ c₂ : ℝ)
    (h₁ : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ h₀)).HasEigenvalue z → ‖z‖ ≤ c₁)
    (h₂ : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ hτ
      (rootCompactGenerator γ h₀)).HasEigenvalue z → ‖z‖ ≤ c₂) :
    ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance (ρ.tprod τ) hT
      (rootCompactGenerator γ h₀)).HasEigenvalue z → ‖z‖ ≤ c₁ + c₂ := by
  classical
  let Z := rootCompactGenerator (I := I) γ h₀
  let D := finiteRepresentationDifferential inferInstance ρ hρ Z
  let B := finiteRepresentationDifferential inferInstance τ hτ Z
  let Dᵢ := imaginaryFiniteRepresentationDifferential inferInstance ρ hρ Z
  let Bᵢ := imaginaryFiniteRepresentationDifferential inferInstance τ hτ Z
  let T := imaginaryFiniteRepresentationDifferential inferInstance (ρ.tprod τ) hT Z
  let S := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top D.eigenspaces_iSupIndep
    (iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period inferInstance ρ hρ γ hγ h₀
      hadd a ha hperiod)
  let R := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top B.eigenspaces_iSupIndep
    (iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period inferInstance τ hτ γ hγ h₀
      hadd a ha hperiod)
  let b := S.collectedBasis (fun z ↦ Module.finBasis ℂ (D.eigenspace z))
  let e := R.collectedBasis (fun z ↦ Module.finBasis ℂ (B.eigenspace z))
  have hD (i : _) : D (b i) = i.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (S.collectedBasis_mem _ i)
  have hB (j : _) : B (e j) = j.1 • e j :=
    Module.End.mem_eigenspace_iff.mp (R.collectedBasis_mem _ j)
  have hDi (i : _) : Dᵢ (b i) = (Complex.I * i.1) • b i := by
    rw [show Dᵢ (b i) = Complex.I • D (b i) from rfl, hD, smul_smul]
  have hBi (j : _) : Bᵢ (e j) = (Complex.I * j.1) • e j := by
    rw [show Bᵢ (e j) = Complex.I • B (e j) from rfl, hB, smul_smul]
  have hT' (i j : _) : T (b i ⊗ₜ[ℂ] e j) =
      (Complex.I * i.1 + Complex.I * j.1) • (b i ⊗ₜ[ℂ] e j) := by
    dsimp only [T]
    rw [imaginaryFiniteRepresentationDifferential_apply,
      ← finiteRepresentationDifferential_apply inferInstance (ρ.tprod τ) hT,
      finiteRepresentationDifferential_tprod_tmul ρ τ _ _ _ hρ hτ hT Z, hD, hB]
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul,
      add_smul]
  apply eigenvalue_norm_le_of_eigenbasis T (b.tensorProduct e)
    (fun i ↦ Complex.I * i.1.1 + Complex.I * i.2.1) (c₁ + c₂)
  · rintro ⟨i,j⟩
    simpa only [Basis.tensorProduct_apply] using hT' i j
  · rintro ⟨i,j⟩
    have hi := h₁ _ (Module.End.hasEigenvalue_of_hasEigenvector (x := b i)
      ⟨Module.End.mem_eigenspace_iff.mpr (hDi i), b.ne_zero i⟩)
    have hj := h₂ _ (Module.End.hasEigenvalue_of_hasEigenvector (x := e j)
      ⟨Module.End.mem_eigenspace_iff.mpr (hBi j), e.ne_zero j⟩)
    exact (norm_add_le _ _).trans (add_le_add hi hj)

end Langlands.RealCoveringGroups
