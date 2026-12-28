import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationRecovery
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationDifferential

/-!
# Quarter rotations in the normalizer tensor representation

The tensor representation of Lemma 10.2 acts at a quarter rotation by the
tensor product of the corresponding Weyl reflection and the quarter action
of the pseudospherical extension.

Home node: `unitary_shimura.petite_rotation_differential`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

variable {G H K E F N : Type*} [Group K] [TopologicalSpace K] [Group N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [ChartedSpace H K]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- At a quarter rotation in the normalizer, the tensor action is the
product of the Weyl operator and the normalized sum of the identity and
the pseudospherical endpoint operator.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem normalizerTensor_quarter_of_sq_eq_neg_one
    (M : Subgroup N) [M.Normal] (j : N →* K) (σ : Representation ℂ (N ⧸ M) E)
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (4 * Real.pi) = 1)
    (hlevel : ∀ z : ℂ, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hA : μ₀ (γ Real.pi) * μ₀ (γ Real.pi) = -1)
    (n : N) (hn : j n = γ (Real.pi / 2)) :
    normalizerTensorRepresentation M (μ₀.comp j) σ n =
      ((Real.sqrt 2 : ℂ) / 2) •
        ((σ (n : N ⧸ M)).rTensor F * (1 + (μ₀ (γ Real.pi)).lTensor E)) := by
  have hquarter := (pseudospherical_differential_and_quarter_of_sq_eq_neg_one
    hF μ₀ hμ₀ γ hγ h0 hmul hperiod hlevel hA).2
  apply TensorProduct.ext'
  intro e f
  change (σ (n : N ⧸ M) e) ⊗ₜ[ℂ] (μ₀ (j n) f) = _
  rw [hn, hquarter]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.tmul_smul, TensorProduct.tmul_add, map_add]

local instance petiteRotationTensorRealModule : Module ℝ (E ⊗[ℂ] F) :=
  Module.restrictScalars ℝ ℂ _
local instance petiteRotationTensorScalarTower : IsScalarTower ℝ ℂ (E ⊗[ℂ] F) :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- The infinitesimal action of a genuine petite extension of the normalizer
tensor action is the endpoint operator times the Weyl reflection shifted by
one half.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem petite_normalizerTensor_rotation_differential
    (M : Subgroup N) [M.Normal] (j : N →* K) (σ : Representation ℂ (N ⧸ M) E)
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (hEF : Module.Finite ℂ (E ⊗[ℂ] F))
    (μ : Representation ℂ K (E ⊗[ℂ] F))
    (hμ : IsSmoothFiniteRepresentation (I := I) hEF μ)
    (hres : μ.comp j = normalizerTensorRepresentation M (μ₀.comp j) σ)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (4 * Real.pi) = 1)
    (hlevel₀ : ∀ z : ℂ, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hlevel : ∀ z : ℂ, (imaginaryFiniteRepresentationDifferential hEF μ hμ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hg : μ (γ (2 * Real.pi)) = -1)
    (hA : μ₀ (γ Real.pi) * μ₀ (γ Real.pi) = -1)
    (n : N) (hn : j n = γ (Real.pi / 2)) (hsq : (n : N ⧸ M) ^ 2 = 1) :
    finiteRepresentationDifferential hEF μ hμ (rootCompactGenerator (I := I) γ h0) =
      (μ₀ (γ Real.pi)).lTensor E * ((σ (n : N ⧸ M)).rTensor F - (1 / 2 : ℂ) • 1) := by
  let A := (μ₀ (γ Real.pi)).lTensor E
  let S := (σ (n : N ⧸ M)).rTensor F
  let q := μ.asGroupHom (γ (Real.pi / 2))
  have hA' : A * A = -1 := by
    change (μ₀ (γ Real.pi)).lTensor E * (μ₀ (γ Real.pi)).lTensor E = -1
    have h1 : (1 : Module.End ℂ F).lTensor E = 1 := LinearMap.lTensor_id E F
    rw [← LinearMap.lTensor_mul, hA, ← neg_one_smul ℂ (1 : Module.End ℂ F),
      LinearMap.lTensor_smul, h1]
    exact neg_one_smul ℂ (1 : Module.End ℂ (E ⊗[ℂ] F))
  have hS : S * S = 1 := by
    change (σ (n : N ⧸ M)).rTensor F * (σ (n : N ⧸ M)).rTensor F = 1
    have h1 : (1 : Module.End ℂ E).rTensor F = 1 := LinearMap.rTensor_id F E
    rw [← LinearMap.rTensor_mul, ← map_mul, ← pow_two, hsq, map_one, h1]
  have hAS : Commute A S := by
    show A * S = S * A
    apply TensorProduct.ext'
    intro v u
    simp only [A, S, Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  have hq : (q : Module.End ℂ (E ⊗[ℂ] F)) = ((Real.sqrt 2 : ℂ) / 2) • (S * (1 + A)) := by
    change μ (γ (Real.pi / 2)) = _
    rw [← hn, show μ (j n) = normalizerTensorRepresentation M (μ₀.comp j) σ n from
      DFunLike.congr_fun hres n]
    exact normalizerTensor_quarter_of_sq_eq_neg_one M j σ hF μ₀ hμ₀ γ hγ h0 hmul
      hperiod hlevel₀ hA n hn
  have hneg : γ (-(Real.pi / 2)) = (γ (Real.pi / 2))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hpi : γ Real.pi = (γ (Real.pi / 2)) ^ 2 := by
    rw [pow_two, ← hmul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  rw [genuine_petite_rotation_differential hEF μ hμ γ hγ h0 hmul hperiod hg hlevel, hneg]
  have hμpi : μ (γ Real.pi) = μ (γ (Real.pi / 2)) ^ 2 :=
    (congrArg μ hpi).trans (map_pow μ _ _)
  rw [hμpi]
  have hinv : μ (γ (Real.pi / 2))⁻¹ = (↑q⁻¹ : Module.End ℂ (E ⊗[ℂ] F)) :=
    congrArg Units.val (map_inv μ.asGroupHom _)
  rw [hinv]
  exact petite_quarter_expression_of_tensor_factors A S q hA' hS hAS hq

end Langlands.RealCoveringGroups
