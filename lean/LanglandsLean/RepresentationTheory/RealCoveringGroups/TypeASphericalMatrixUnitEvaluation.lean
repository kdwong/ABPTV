import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative
import LieGroups.LinearLieAlgebra
import Mathlib.Analysis.Matrix.Normed

/-! # Matrix-unit evaluation in the type A spherical principal series -/

noncomputable section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iᵣ" => 𝓘(ℝ, ℝ)
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- At the identity, an upper triangular matrix unit acts on the original
smooth scalar inducing functions by its normalized inducing differential.

Blueprint: unitary_shimura.type_a_matrix_unit_evaluation
-/
theorem typeASphericalDifferentiatedAction_matrixUnit_identity
    {K : Type*} [Monoid K] (ι : K →* GL)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ))
    (i j : J) (hij : i ≤ j) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let P := smoothFiniteCoinducedSubrepresentation Iₘ ι (B).subtype σ
    let d := differentiatedInducedAction (I := Iₘ) ι (B).subtype σ
    let χ := ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    ∀ f : P.toSubmodule,
      (d ((1 : ℂ) ⊗ₜ[ℝ] (E).symm (Matrix.single i j 1)) f).val.val 1 =
        χ (if i = j then Pi.single i 1 else 0) * f.val.val 1 := by
  intro σ P d χ f
  let X : M := Matrix.single i j 1
  let a (t : ℝ) := if i = j then Real.exp t - 1 else t
  let m (t : ℝ) : M := 1 + a t • X
  have ha : ContDiff ℝ ∞ a := by
    by_cases h : i = j
    · simpa only [a, if_pos h] using Real.contDiff_exp.sub contDiff_const
    · unfold a
      simp only [if_neg h]
      exact contDiff_id
  have ha₀ : a 0 = 0 := by by_cases h : i = j <;> simp [a, h]
  have hda : HasDerivAt a 1 0 := by
    by_cases h : i = j
    · simpa only [a, if_pos h, Real.exp_zero] using (Real.hasDerivAt_exp 0).sub_const 1
    · unfold a
      simp only [if_neg h]
      exact hasDerivAt_id 0
  have hm : ContDiff ℝ ∞ m := contDiff_const.add (ha.smul contDiff_const)
  have hdm : HasDerivAt m X 0 := by
    simpa only [m, one_smul] using (hda.smul_const X).const_add (1 : M)
  have hupper (t : ℝ) : (m t).IsUpperTriangular := by
    intro u v huv
    change v < u at huv
    have hentry : ¬ (i = u ∧ j = v) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hij) huv
    simp [m, X, hentry, huv.ne']
  have hdiag (t : ℝ) (k : J) : m t k k = if i = j ∧ k = i then Real.exp t else 1 := by
    by_cases h : i = j
    · subst j
      by_cases hk : k = i
      · subst k
        simp [m, a, X]
      · simp [m, a, X, hk, Ne.symm hk]
    · have hn : ¬ (i = k ∧ j = k) := fun hk ↦ h (hk.1.trans hk.2.symm)
      simp [m, X, h, hn]
  have hdet (t : ℝ) : (m t).det ≠ 0 := by
    rw [det_of_isUpperTriangular (hupper t)]
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    rw [hdiag]
    split
    · exact Real.exp_ne_zero _
    · exact one_ne_zero
  let γ (t : ℝ) : GL := GeneralLinearGroup.mkOfDetNeZero (m t) (hdet t)
  let b (t : ℝ) : B := ⟨γ t, hupper t⟩
  have hγ₀ : γ 0 = 1 := by
    apply Units.ext
    change m 0 = 1
    simp [m, ha₀]
  have hγ : ContMDiff Iᵣ Iₘ ∞ γ := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact hm.contMDiff
  have hval : ContMDiff Iₘ Iₘ ∞ (Units.val : GL → M) := Units.contMDiff_val
  have hγd : mfderiv Iᵣ Iₘ γ 0 (1 : ℝ) = (E).symm X := by
    have hchain := mfderiv_comp_apply_of_eq (f := γ) (g := Units.val) (x := (0 : ℝ))
      (hval.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) hγ₀ (1 : ℝ)
    change mfderiv Iᵣ Iₘ m 0 (1 : ℝ) = _ at hchain
    rw [mfderiv_eq_fderiv, hdm.hasFDerivAt.fderiv] at hchain
    change (1 : ℝ) • X = _ at hchain
    rw [one_smul] at hchain
    have hE := DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := M))
      (mfderiv Iᵣ Iₘ γ 0 (1 : ℝ))
    apply (E).injective
    exact (hE.trans hchain.symm).trans ((E).apply_symm_apply X).symm
  let u : J → ℝ := if i = j then Pi.single i 1 else 0
  let L (t : ℝ) : J → ℝ := t • u
  have hlog (t : ℝ) : (typeAUpperTriangularLog (b t)).toAdd = L t := by
    funext k
    change Real.log (m t k k) = L t k
    rw [hdiag]
    by_cases h : i = j
    · subst j
      by_cases hk : k = i <;> simp [L, u, hk]
    · simp [L, u, h]
  have hcov : (f.val.val ∘ γ) =
      fun t ↦ Complex.exp (χ (L t)) * f.val.val 1 := by
    funext t
    have hc := f.val.property (b t) (1 : GL)
    change f.val.val ((b t).val * 1) = σ (b t) (f.val.val 1) at hc
    rw [mul_one] at hc
    change f.val.val (γ t) = _
    rw [hc]
    change Complex.exp (χ ((typeAUpperTriangularLog (b t)).toAdd)) •
      (1 : Module.End ℂ ℂ) (f.val.val 1) = _
    rw [hlog, Module.End.one_apply, smul_eq_mul]
  let L₀ : ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ u
  have hL : MDifferentiableAt Iᵣ 𝓘(ℝ, J → ℝ) L 0 :=
    (L₀.contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have hLd : mvfderiv Iᵣ L 0 (1 : ℝ) = u := by
    have he := DFunLike.congr_fun (L₀.mfderiv_eq (x := (0 : ℝ))) (1 : ℝ)
    exact he.trans (one_smul ℝ u)
  have hd := normalized_exponential_mfderiv_affine Iᵣ χ (0 : (J → ℝ) →ₗ[ℝ] ℂ)
    L (fun _ : ℝ ↦ f.val.val 1) 0 hL mdifferentiableAt_const (by simp [L]) (1 : ℝ) (0 : ℂ)
  simp only [zero_smul, add_zero, LinearMap.zero_apply, zero_mul, zero_add, mvfderiv_const,
    _root_.zero_apply, hLd] at hd
  have hchain := mfderiv_comp_apply_of_eq (f := γ) (g := f.val.val) (x := (0 : ℝ))
    (f.property.1.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) hγ₀ (1 : ℝ)
  rw [hγd, hcov] at hchain
  rw [differentiatedInducedAction_tmul_apply, one_smul]
  have hone : (fun g : GL ↦ f.val.val (1 * g)) = f.val.val := funext fun g ↦ by rw [one_mul]
  change mvfderiv Iₘ (fun g : GL ↦ f.val.val (1 * g)) 1 ((E).symm X) = _
  rw [hone]
  exact hchain.symm.trans hd

end Langlands.RealCoveringGroups
