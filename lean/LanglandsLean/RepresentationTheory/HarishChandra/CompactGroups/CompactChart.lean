import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Basic

/-! # The open cell integral as a compact integral -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.RealCoveringGroups

variable {R X N : Type*} [TopologicalSpace R] [TopologicalSpace X]
  [CompactSpace X] [TopologicalSpace N] [MeasurableSpace R] [OpensMeasurableSpace R]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace N] [OpensMeasurableSpace N]

/-- The change of measure on the compact quotient gives the integral
on the open cell, including absolute convergence.

Blueprint: unitary_shimura.compact_chart
-/
theorem compact_chart (p : R → X) (hp : Topology.IsQuotientMap p) (κ : N → X)
    (hκ : Continuous κ) (dk : Measure R) [IsFiniteMeasure dk] (μ : Measure N)
    (w : N → ℝ≥0∞) (hw : Measurable w) (hf : ∀ᵐ n ∂μ, w n < ∞)
    (hm : dk.map p = (μ.withDensity w).map κ)
    (Y : R → ℂ) (hY : Continuous Y) (he : ∀ k l, p k = p l → Y k = Y l)
    (b : N → ℂ) (hb : ∀ᵐ n ∂μ, ∀ k, p k = κ n → b n = (w n).toReal • Y k) :
    Integrable b μ ∧ (∫ k, Y k ∂dk) = ∫ n, b n ∂μ := by
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  let F := Y ∘ s
  have heq : F ∘ p = Y := funext fun k ↦ he _ _ (hs (p k))
  have hc : Continuous F := hp.continuous_iff.mpr (heq.symm ▸ hY)
  have hi : Integrable F (dk.map p) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hm] at hi
  have hb' : b =ᵐ[μ] (fun n ↦ (w n).toReal • F (κ n)) :=
    hb.mono fun n hn ↦ hn _ (hs (κ n))
  refine ⟨((integrable_withDensity_iff_integrable_smul' hw hf).mp
    (hi.comp_aemeasurable hκ.measurable.aemeasurable)).congr hb'.symm, ?_⟩
  calc
    _ = ∫ x, F x ∂(dk.map p) := by
      rw [integral_map hp.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
      exact congrArg (fun f ↦ ∫ k, f k ∂dk) heq.symm
    _ = _ := by
      rw [hm, integral_map hκ.measurable.aemeasurable hc.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw hf]
      exact integral_congr_ae hb'.symm

end Langlands.RealCoveringGroups
