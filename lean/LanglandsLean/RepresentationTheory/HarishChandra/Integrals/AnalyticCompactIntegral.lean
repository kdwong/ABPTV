import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AnalyticCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Holomorphic extension and differentiation of compact integrals -/

noncomputable section

open MeasureTheory Filter Metric
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {R : Type*} [TopologicalSpace R] [CompactSpace R]
  [MeasurableSpace R] [OpensMeasurableSpace R]

set_option maxHeartbeats 650000 in
/-- Holomorphic extension on local discs before integration suffices for
analyticity and the derivative identity of the compact integral.

Blueprint: unitary_shimura.analytic_compact_integral
-/
theorem analytic_compact_integral (dk : Measure R) [IsFiniteMeasure dk]
    (b b₁ : ℝ → R → ℂ) (t : ℝ)
    (h : ∃ (r : ℝ) (F G : ℂ → R → ℂ), 0 < r ∧
      (∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = b s ∧ G s = b₁ s) ∧
      (∀ z ∈ ball (t : ℂ) r, Continuous (F z)) ∧
      ContinuousOn (Function.uncurry G) (closedBall (t : ℂ) r ×ˢ Set.univ) ∧
      ∀ z ∈ ball (t : ℂ) r, ∀ k, HasDerivAt (fun w ↦ F w k) (G z k) z) :
    AnalyticAt ℝ (fun s ↦ ∫ k, b s k ∂dk) t ∧
    HasDerivAt (fun s ↦ ∫ k, b s k ∂dk) (∫ k, b₁ t k ∂dk) t := by
  obtain ⟨r, F, G, hr, he, hF, hG, hd⟩ := h
  have hb := (isCompact_closedBall (t : ℂ) r).prod (isCompact_univ (X := R))
  obtain ⟨C, hC⟩ := hb.exists_bound_of_continuousOn hG
  let I := fun z ↦ ∫ k, F z k ∂dk
  have hi (z : ℂ) (hz : z ∈ ball (t : ℂ) r) :
      HasDerivAt I (∫ k, G z k ∂dk) z := by
    have hs := isOpen_ball.mem_nhds hz
    have hg : Continuous (G z) := by
      rw [← continuousOn_univ]
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun k _ ↦ ⟨ball_subset_closedBall hz, Set.mem_univ k⟩)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := dk) (F := F) (F' := G) (bound := fun _ ↦ C) hs
      ((eventually_mem_set.mpr hs).mono fun y hy ↦ (hF y hy).aestronglyMeasurable)
      ((hF z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hg.aestronglyMeasurable (Eventually.of_forall fun k w hw ↦
        hC (w,k) ⟨ball_subset_closedBall hw, Set.mem_univ _⟩)
      (integrable_const _) (Eventually.of_forall fun k w hw ↦ hd w hw k)).2
  have ht : (t : ℂ) ∈ ball (t : ℂ) r := mem_ball_self hr
  have hf : DifferentiableOn ℂ I (ball (t : ℂ) r) := fun z hz ↦
    (hi z hz).differentiableAt.differentiableWithinAt
  have ha : AnalyticAt ℝ I (t : ℂ) := (hf.analyticAt (isOpen_ball.mem_nhds ht)).restrictScalars
  have heq : (fun s : ℝ ↦ I s) =ᶠ[𝓝 t] (fun s ↦ ∫ k, b s k ∂dk) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt (isOpen_ball.mem_nhds ht)] with s hs
    unfold I
    rw [(he s hs).1]
  refine ⟨(ha.comp (Complex.ofRealCLM.analyticAt _)).congr heq, ?_⟩
  rw [← (he t ht).2]
  exact (hi _ ht).comp_ofReal.congr_of_eventuallyEq heq.symm

end Langlands.RealCoveringGroups
