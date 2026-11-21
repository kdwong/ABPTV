import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic

/-! # Differentiation of a compact Haar integral along translations -/

open MeasureTheory Filter Set

namespace Langlands.RealCoveringGroups

/-- For a compact group with a finite left-invariant measure, the integral
of the derivative of a continuous function along left translation vanishes
when the derivatives depend continuously on the parameter and the point.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem integral_leftTranslation_derivative_eq_zero
    {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousMul K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    (c : ℝ → K) (f : K → ℂ) (D : ℝ → K → ℂ) (hf : Continuous f)
    (hD : Continuous fun p : ℝ × K ↦ D p.1 p.2)
    (hd : ∀ (t : ℝ) (k : K), HasDerivAt (fun s ↦ f (c s * k)) (D t k) t) :
    (∫ k, D 0 k ∂μ) = 0 := by
  let F (t : ℝ) (k : K) := f (c t * k)
  have hF (t : ℝ) : Continuous (F t) := hf.comp (continuous_const.mul continuous_id)
  have hc : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ (univ : Set K)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B, hB⟩ := hc.bddAbove_image hD.norm.continuousOn
  have hbound (k : K) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) : ‖D t k‖ ≤ B :=
    hB ⟨(t, k), ⟨Metric.ball_subset_closedBall ht, mem_univ k⟩, rfl⟩
  have hFint : Integrable (F 0) μ :=
    (hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ : K ↦ B) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF t).aestronglyMeasurable)
    hFint hD0.aestronglyMeasurable (Eventually.of_forall hbound)
    (integrable_const _) (Eventually.of_forall fun k t _ ↦ hd t k)).2
  have hconst : (fun t ↦ ∫ k, F t k ∂μ) = fun _ : ℝ ↦ ∫ k, f k ∂μ := by
    funext t
    exact integral_mul_left_eq_self f (c t)
  rw [hconst] at hI
  exact hI.unique (hasDerivAt_const _ _)

/-- Integration by parts along a curve of left translations through the
identity, expressed using the product rule for the two scalar functions.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem integral_leftTranslation_product_derivative_eq_zero
    {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousMul K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    (c : ℝ → K) (hc : Continuous c) (hc₀ : c 0 = 1)
    (a f : K → ℂ) (Da Df : ℝ → K → ℂ) (ha : Continuous a) (hf : Continuous f)
    (hDa : Continuous fun p : ℝ × K ↦ Da p.1 p.2)
    (hDf : Continuous fun p : ℝ × K ↦ Df p.1 p.2)
    (hda : ∀ (t : ℝ) (k : K), HasDerivAt (fun s ↦ a (c s * k)) (Da t k) t)
    (hdf : ∀ (t : ℝ) (k : K), HasDerivAt (fun s ↦ f (c s * k)) (Df t k) t) :
    (∫ k, Da 0 k * f k + a k * Df 0 k ∂μ) = 0 := by
  let D (t : ℝ) (k : K) := Da t k * f (c t * k) + a (c t * k) * Df t k
  have htr : Continuous (fun p : ℝ × K ↦ c p.1 * p.2) :=
    (hc.comp continuous_fst).mul continuous_snd
  have hD : Continuous (fun p : ℝ × K ↦ D p.1 p.2) :=
    (hDa.mul (hf.comp htr)).add ((ha.comp htr).mul hDf)
  have h := integral_leftTranslation_derivative_eq_zero μ c
    (fun k ↦ a k * f k) D (ha.mul hf) hD (fun t k ↦ (hda t k).mul (hdf t k))
  simpa only [D, hc₀, one_mul] using h

end Langlands.RealCoveringGroups
