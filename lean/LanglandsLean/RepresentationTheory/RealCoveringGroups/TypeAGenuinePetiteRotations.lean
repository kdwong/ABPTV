import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteSigns

/-! # Doubled weight coordinates for genuine compact rotations -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {L H K F E : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [AddCommGroup E] [Module ℂ E]

/-- If an occurring doubled weight is integral, the genuine action and
level-two bound force its absolute value to be one or three. -/
theorem abs_doubled_weight_of_genuine_petite_rotation
    (hF : Module.Finite ℂ F) (μ : Representation ℂ K F)
    (hμ : IsSmoothFiniteRepresentation (I := I) hF μ)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hg : μ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ a, (imaginaryFiniteRepresentationDifferential hF μ hμ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue a → ‖a‖ ≤ 2)
    (m : ℤ) (v : F) (hv : v ≠ 0)
    (hm : (2 : ℂ) • imaginaryFiniteRepresentationDifferential hF μ hμ
      (rootCompactGenerator (I := I) γ h0) v = (m : ℂ) • v) :
    |m| = 1 ∨ |m| = 3 := by
  let D := finiteRepresentationDifferential hF μ hμ (rootCompactGenerator (I := I) γ h0)
  let A := imaginaryFiniteRepresentationDifferential hF μ hμ (rootCompactGenerator (I := I) γ h0)
  change (2 : ℂ) • A v = _ at hm
  have hAv : A v = ((m : ℂ) / 2) • v := by
    have h := congrArg (fun x : F ↦ (1 / 2 : ℂ) • x) hm
    rw [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℂ)⁻¹] using h
  have heig := Module.End.hasEigenvalue_of_hasEigenvector
    (f := A) ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
  have hnorm := hlevel _ heig
  rw [norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    at hnorm
  have hbound : |m| ≤ 4 := by exact_mod_cast (show |(m : ℝ)| ≤ 4 by linarith)
  have hDv : D v = (-(m : ℂ) / 2 * Complex.I) • v := by
    have h := congrArg (fun x : F ↦ -Complex.I • x) hAv
    change -Complex.I • (Complex.I • D v) = _ at h
    rw [smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
    simpa only [neg_div, neg_mul, mul_comm Complex.I] using h
  have hodd : ¬ Even m := by
    rintro ⟨a, ha⟩
    have h := oneParameter_apply_of_eigenvector hF μ hμ γ hγ h0 hadd v _ hDv (2 * Real.pi)
    have he : (-(m : ℂ) / 2 * Complex.I) * (↑(2 * Real.pi) : ℂ) =
        (-a : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      rw [ha]
      push_cast
      ring
    rw [hg, LinearMap.neg_apply, Module.End.one_apply, he,
      Complex.exp_int_mul_two_pi_mul_I, one_smul] at h
    exact (show (-1 : ℂ) ≠ 1 by norm_num)
      (smul_left_injective ℂ hv (by simpa only [neg_one_smul, one_smul] using h))
  rw [Int.even_iff] at hodd
  by_cases hm₀ : 0 ≤ m
  · rw [abs_of_nonneg hm₀] at hbound ⊢
    omega
  · rw [abs_of_neg (lt_of_not_ge hm₀)] at hbound ⊢
    omega

/-- For the pseudospherical factor the doubled imaginary generator is
the half-rotation action multiplied by $\mathrm i$. -/
theorem doubled_pseudospherical_rotation
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (4 * Real.pi) = 1)
    (hlevel : ∀ a, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue a → ‖a‖ ≤ 1 / 2)
    (hA : μ₀ (γ Real.pi) * μ₀ (γ Real.pi) = -1) :
    (2 : ℂ) • imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) γ h0) = Complex.I • μ₀ (γ Real.pi) := by
  have hL : μ₀ (γ (-Real.pi)) * μ₀ (γ Real.pi) = 1 := by
    rw [← map_mul, ← hadd, neg_add_cancel, h0, map_one]
  have hInv : μ₀ (γ (-Real.pi)) = -μ₀ (γ Real.pi) := by
    calc
      _ = μ₀ (γ (-Real.pi)) * (μ₀ (γ Real.pi) * -μ₀ (γ Real.pi)) := by
        rw [mul_neg, hA, neg_neg, mul_one]
      _ = -μ₀ (γ Real.pi) := by rw [← mul_assoc, hL, one_mul]
  change (2 : ℂ) • (Complex.I • finiteRepresentationDifferential hF μ₀ hμ₀
    (rootCompactGenerator (I := I) γ h0)) = _
  rw [pseudospherical_rotation_differential hF μ₀ hμ₀ γ hγ h0 hadd hperiod hlevel, hInv]
  module

variable {N : Type*} [Group N]

local instance typeAPetiteRotationTensorRealModule : Module ℝ (E ⊗[ℂ] F) :=
  Module.restrictScalars ℝ ℂ _
local instance typeAPetiteRotationTensorScalarTower : IsScalarTower ℝ ℂ (E ⊗[ℂ] F) :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- In the order with the spin factor first, the doubled differential
on a normalizer tensor extension is $A\otimes(2S-1)$, where $A$ is
the endpoint action multiplied by $\mathrm i$. -/
theorem doubled_petite_normalizerTensor_rotation
    (M : Subgroup N) [M.Normal] (j : N →* K) (σ : Representation ℂ (N ⧸ M) E)
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (hEF : Module.Finite ℂ (E ⊗[ℂ] F)) (μ : Representation ℂ K (E ⊗[ℂ] F))
    (hμ : IsSmoothFiniteRepresentation (I := I) hEF μ)
    (hres : μ.comp j = normalizerTensorRepresentation M (μ₀.comp j) σ)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (4 * Real.pi) = 1)
    (hlevel₀ : ∀ a, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue a → ‖a‖ ≤ 1 / 2)
    (hlevel : ∀ a, (imaginaryFiniteRepresentationDifferential hEF μ hμ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue a → ‖a‖ ≤ 2)
    (hg : μ (γ (2 * Real.pi)) = -1)
    (hA : μ₀ (γ Real.pi) * μ₀ (γ Real.pi) = -1)
    (q : N) (hq : j q = γ (Real.pi / 2)) (hsq : (q : N ⧸ M) ^ 2 = 1) :
    let e := TensorProduct.comm ℂ E F
    let D := (2 : ℂ) • imaginaryFiniteRepresentationDifferential hEF μ hμ
      (rootCompactGenerator (I := I) γ h0)
    let A := Complex.I • μ₀ (γ Real.pi)
    let S := σ (q : N ⧸ M)
    ∀ x, e (D x) = TensorProduct.map A ((2 : ℂ) • S - 1) (e x) := by
  intro e D A S x
  have hd := petite_normalizerTensor_rotation_differential M j σ hF μ₀ hμ₀
    hEF μ hμ hres γ hγ h0 hadd hperiod hlevel₀ hlevel hg hA q hq hsq
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    change e ((2 : ℂ) • (Complex.I •
      finiteRepresentationDifferential hEF μ hμ (rootCompactGenerator (I := I) γ h0) (v ⊗ₜ[ℂ] w))) =
        TensorProduct.map A ((2 : ℂ) • S - 1) (e (v ⊗ₜ[ℂ] w))
    rw [hd]
    simp only [e, A, S, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_sub, map_smul,
      TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_sub, smul_smul]
    module
  | add u v hu hv => simp only [map_add, hu, hv]

end Langlands.RealCoveringGroups
