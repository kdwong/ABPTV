import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Differentiation of the actual compact-interval integral

Joint continuity supplies the local uniform derivative bound on an
original compact rectangle. The original derivative and integrability
hypotheses of dominated differentiation are then derived explicitly.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1800000 in
/-- The parameter derivative of an actual compact-interval integral is
the integral of the actual derivative, from joint continuity alone.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDerivAt_intervalIntegral_of_joint_continuous
    (F F₁ : ℝ → ℝ → ℂ)
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hF₁ : Continuous (fun p : ℝ × ℝ ↦ F₁ p.1 p.2))
    (hderiv : ∀ (x t : ℝ), HasDerivAt (fun y ↦ F y t) (F₁ x t) x)
    (a b x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F₁ x₀ t) x₀ := by
  let s := Icc (x₀ - 1) (x₀ + 1)
  let rectangle := s ×ˢ uIcc a b
  have hcompact : IsCompact rectangle := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image (continuous_norm.comp hF₁).continuousOn
  have hs : s ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hc (x : ℝ) : Continuous (fun t ↦ F x t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hc₁ (x : ℝ) : Continuous (fun t ↦ F₁ x t) :=
    hF₁.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ᵐ t : ℝ, t ∈ Ι a b → ∀ x ∈ s, ‖F₁ x t‖ ≤ C := by
    apply Eventually.of_forall
    intro t ht x hx
    exact hC ⟨(x, t), ⟨hx, uIoc_subset_uIcc ht⟩, rfl⟩
  have hdiff : ∀ᵐ t : ℝ, t ∈ Ι a b → ∀ x ∈ s,
      HasDerivAt (fun y ↦ F y t) (F₁ x t) x := by
    exact Eventually.of_forall fun t _ x _ ↦ hderiv x t
  obtain ⟨_, h⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun x ↦ (hc x).aestronglyMeasurable)
    ((hc x₀).intervalIntegrable a b) (hc₁ x₀).aestronglyMeasurable hbound
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C) volume a b) hdiff
  exact h

end Langlands.RealCoveringGroups
