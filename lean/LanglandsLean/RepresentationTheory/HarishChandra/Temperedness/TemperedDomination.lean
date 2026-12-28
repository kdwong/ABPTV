import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.IwasawaBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # From a tempered coefficient bound to a uniform integrable majorant -/

noncomputable section

open MeasureTheory Filter

namespace Langlands.RealCoveringGroups.Iwasawa

variable {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]
  (du : Measure U) [IsFiniteMeasure du] (μ : Measure N) [SigmaFinite μ]
  (act : U → N → N) (hm : Measurable (fun x : U × N ↦ act x.1 x.2))
  (hp : ∀ u, MeasurePreserving (act u) μ μ)

include hm hp

/-- The function on the product is integrable and hence its integral in
the compact variable is an integrable function of the other variable.

Blueprint: unitary_shimura.tempered_domination
-/
theorem integrable_average {D : N → ℝ} (hd : Measurable D) (hD : Integrable D μ) :
    Integrable (fun x : U × N ↦ D (act x.1 x.2)) (du.prod μ) := by
  have hi (u : U) : Integrable D (μ.map (act u)) := by rwa [(hp u).map_eq]
  refine (integrable_prod_iff (hd.comp hm).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun u ↦ (hi u).comp_aemeasurable (hp u).measurable.aemeasurable
  · apply (integrable_const (∫ n, ‖D n‖ ∂μ)).congr
    refine Eventually.of_forall fun u ↦ ?_
    have he := integral_map (hp u).measurable.aemeasurable (hi u).norm.aestronglyMeasurable
    rw [(hp u).map_eq] at he
    exact he

variable {ι : Type*} [Fintype ι]
  (H : N → ι → ℝ) (hH : ∀ i, Measurable (fun n ↦ H n i))
  (ρ ν : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hν : ∀ i, 0 ≤ ν i)
  (c : ℝ → N → N)
  (hc : ∀ t : ℝ, 0 ≤ t → ∀ n u i,
    H (act u n) i ≤ H (act u (c t n)) i ∧ H (act u (c t n)) i ≤ 0)

include hH hρ hν hc

set_option maxHeartbeats 650000 in
/-- A single positive scalar kernel gives a uniform integrable bound.
The weight allows the polynomial loss in the weak inequality.

Blueprint: unitary_shimura.tempered_domination
-/
theorem tempered_domination (W : N → ℝ) (hW : Measurable W) (hw : 0 ≤ W)
    (hg : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun n ↦ W n * Real.exp (∑ i, (ρ i + ε * ν i) * H n i)) μ)
    (b : ℝ → N → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖b t n‖ ≤ C * ∫ u,
      W (act u n) * Real.exp (∑ i, ((ρ i + ν i) * H (act u n) i +
        (ρ i - ν i) * H (act u (c t n)) i)) ∂du) :
    ∃ f : N → ℝ, Integrable f μ ∧ ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖b t n‖ ≤ f n := by
  obtain ⟨ε, hε, he, hr⟩ := positive_scale ρ ν hρ hν
  let D := fun n ↦ W n * Real.exp (∑ i, (ρ i + ε * ν i) * H n i)
  have hd : Measurable D := by
    unfold D
    refine hW.mul (Real.measurable_exp.comp ?_)
    exact Finset.measurable_fun_sum _ fun i _ ↦ (hH i).const_mul _
  have hD := integrable_average du μ act hm hp hd (hg ε hε he)
  refine ⟨fun n ↦ C * ∫ u, D (act u n) ∂du, hD.integral_prod_right.const_mul _, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 0] with t ht ht'
  filter_upwards [ht, hD.prod_left_ae] with n hn hi
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine integral_mono_of_nonneg (Eventually.of_forall fun u ↦
    mul_nonneg (hw _) (Real.exp_pos _).le) hi (Eventually.of_forall fun u ↦ ?_)
  exact mul_le_mul_of_nonneg_left (kernel_bound ρ ν hν he hr _ _ (hc t ht' n u)) (hw _)

end Langlands.RealCoveringGroups.Iwasawa
