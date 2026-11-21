import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFourierScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEndpointWeights
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Rank-one scalar action on compact multiplicity maps

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
For representations `μ` and `μ₀` on the actual compact spaces, the integral
below is evaluated on a linear map `φ : V →ₗ[ℂ] W`. Restriction to the
existing equivariant maps gives its action on compact multiplicities.
The quarter-rotation acts on the original inducing value space `W`.
The comparison theorem keeps its phase and uses the actual Fourier integral.
-/

noncomputable section

open Real MeasureTheory

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

/-- The normalized compact rank-one integral, evaluated on a compact multiplicity map.
The parameter `κ` is a minimal inducing weight, whose centered moment normalizes the integral.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def rankOneMultiplicityIntegral (r : ℝ → K) (μ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (κ s : ℝ) (φ : V →ₗ[ℂ] W) (v : V) : W :=
  (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • φ (μ (r t) v))

omit [IsScalarTower ℝ ℂ W] in
private theorem multiplicity_integral_weight
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (κ s k η : ℝ) (φ : V →ₗ[ℂ] W) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v =
      Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • v)
    (hφ : ∀ t : ℝ, μ₀ (r t) (φ v) =
      Complex.exp (((η * t : ℝ) : ℂ) * Complex.I) • φ v) :
    rankOneMultiplicityIntegral r μ μ₀ κ s φ v =
      (Complex.exp (((-η * (π / 2) : ℝ) : ℂ) * Complex.I) *
        realSineKernelFourierMoment s k / centeredSineKernelMoment s κ) • φ v := by
  unfold rankOneMultiplicityIntegral
  simp_rw [hv, map_smul, smul_smul]
  rw [intervalIntegral.integral_smul_const, map_smul, hφ]
  change (centeredSineKernelMoment s κ)⁻¹ •
    (realSineKernelFourierMoment s k •
      (Complex.exp (((η * -(π / 2) : ℝ) : ℂ) * Complex.I) • φ v)) = _
  rw [show η * -(π / 2) = -η * (π / 2) by ring]
  simp only [smul_smul, div_eq_mul_inv]
  congr 1
  ring

/-- On an outward weight string the normalized integral acts by the product (13.15).
No scalar-action assertion is assumed in this comparison.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneMultiplicityIntegral_outward
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    {s κ : ℝ} (hs : 0 < s) (hκ : |κ| < 1) (n : ℕ)
    (φ : V →ₗ[ℂ] W) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v =
      Complex.exp ((((κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v)
    (hφ : ∀ t : ℝ, μ₀ (r t) (φ v) =
      Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • φ v) :
    rankOneMultiplicityIntegral r μ μ₀ κ s φ v =
      rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ v := by
  rw [multiplicity_integral_weight r μ μ₀ κ s _ κ φ v hv hφ,
    realSineKernelFourierMoment_outward hs (by linarith [(abs_lt.mp hκ).1]) n,
    centeredSineKernelMoment_eq]
  have he := Complex.exp_ne_zero (((-κ * (π / 2) : ℝ) : ℂ) * Complex.I)
  have hf := realSineKernelFourierMoment_ne_zero hs hκ
  congr 1
  field_simp

/-- The two opposite rotation weights have exactly the same scalar.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneMultiplicityIntegral_negative_outward
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    {s κ : ℝ} (hs : 0 < s) (hκ : |κ| < 1) (n : ℕ)
    (φ : V →ₗ[ℂ] W) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v =
      Complex.exp (((-(κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v)
    (hφ : ∀ t : ℝ, μ₀ (r t) (φ v) =
      Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • φ v) :
    rankOneMultiplicityIntegral r μ μ₀ κ s φ v =
      rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ v := by
  rw [multiplicity_integral_weight r μ μ₀ κ s _ (-κ) φ v hv hφ,
    realSineKernelFourierMoment_negative_outward hs
      (by linarith [(abs_lt.mp hκ).1]) n,
    ← centeredSineKernelMoment_neg s κ, centeredSineKernelMoment_eq]
  have he := Complex.exp_ne_zero (((-(-κ) * (π / 2) : ℝ) : ℂ) * Complex.I)
  have hf := realSineKernelFourierMoment_ne_zero hs
    (show |-κ| < 1 by simpa using hκ)
  congr 1
  field_simp

/-- Additivity on opposite rotation weight spaces gives scalar action on their sum.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneMultiplicityIntegral_weight_pair
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    {s κ : ℝ} (hs : 0 < s) (hκ : |κ| < 1) (n : ℕ)
    (φ : V →ₗ[ℂ] W) (v₁ v₂ : V)
    (hp : ∀ t : ℝ, μ (r t) v₁ =
      Complex.exp ((((κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₁)
    (hm : ∀ t : ℝ, μ (r t) v₂ =
      Complex.exp (((-(κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₂)
    (hφp : ∀ t : ℝ, μ₀ (r t) (φ v₁) =
      Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • φ v₁)
    (hφm : ∀ t : ℝ, μ₀ (r t) (φ v₂) =
      Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • φ v₂) :
    rankOneMultiplicityIntegral r μ μ₀ κ s φ (v₁ + v₂) =
      rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ (v₁ + v₂) := by
  have hi (v : V) (k : ℝ)
      (h : ∀ t : ℝ, μ (r t) v =
        Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • v) :
      IntervalIntegrable (fun t : ℝ ↦
        ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • φ (μ (r t) v)) volume 0 π := by
    simp_rw [h, map_smul, smul_smul]
    exact ((intervalIntegrable_realSineKernel hs).mul_continuousOn
      (show Continuous (fun t : ℝ ↦
        Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) by fun_prop).continuousOn).smul_continuousOn
          continuous_const.continuousOn
  have hadd : rankOneMultiplicityIntegral r μ μ₀ κ s φ (v₁ + v₂) =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ v₁ +
        rankOneMultiplicityIntegral r μ μ₀ κ s φ v₂ := by
    unfold rankOneMultiplicityIntegral
    simp_rw [map_add, smul_add]
    rw [intervalIntegral.integral_add (hi v₁ _ hp) (hi v₂ _ hm), map_add, smul_add]
  rw [hadd, rankOneMultiplicityIntegral_outward r μ μ₀ hs hκ n φ v₁ hp hφp,
    rankOneMultiplicityIntegral_negative_outward r μ μ₀ hs hκ n φ v₂ hm hφm,
    map_add, smul_add]

/-- Endpoint equivariance suffices for the scalar formula on the absolute-weight summand.
The target-weight conditions in the preceding comparison are proved here.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rankOneMultiplicityIntegral_equivariant_weight_pair
    (C : Subgroup K) (r : ℝ → K) (hπ : r π ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    {s κ : ℝ} (hs : 0 < s)
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ) (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)) (v₁ v₂ : V)
    (hp : ∀ t : ℝ, μ (r t) v₁ =
      Complex.exp ((((κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₁)
    (hm : ∀ t : ℝ, μ (r t) v₂ =
      Complex.exp (((-(κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₂) :
    rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap (v₁ + v₂) =
      rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ (v₁ + v₂) := by
  have habs : |κ| < 1 := by rcases hκ with rfl | rfl | rfl <;> norm_num
  apply rankOneMultiplicityIntegral_weight_pair r μ μ₀ hs habs n φ.toLinearMap
    v₁ v₂ hp hm
  · apply intertwiner_rotation_weight_of_endpoint C r hπ μ μ₀ hκ hweights φ (n : ℤ) v₁
    simpa only [Int.cast_natCast] using hp
  · have hnegκ : -κ = 0 ∨ -κ = 1 / 2 ∨ -κ = -(1 / 2) := by
      rcases hκ with rfl | rfl | rfl <;> norm_num
    have hnegweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
        (∀ t : ℝ, μ₀ (r t) w₁ =
          Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
        ∀ t : ℝ, μ₀ (r t) w₂ =
          Complex.exp (((-(-κ) * t : ℝ) : ℂ) * Complex.I) • w₂ := by
      intro w
      obtain ⟨w₁, w₂, he, h₁, h₂⟩ := hweights w
      exact ⟨w₂, w₁, he.trans (add_comm _ _), h₂, by simpa only [neg_neg] using h₁⟩
    apply intertwiner_rotation_weight_of_endpoint C r hπ μ μ₀ hnegκ hnegweights
      φ (-(n : ℤ)) v₂
    intro t
    rw [show -κ + 2 * ((-(n : ℤ) : ℤ) : ℝ) = -(κ + 2 * (n : ℝ)) by
      push_cast; ring]
    exact hm t

end Langlands.RealCoveringGroups
