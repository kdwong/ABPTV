import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The open cell and the leading term of a matrix coefficient

We use the convention of induction by right translation. The contraction
of the opposite nilradical by a positive one-parameter group has Jacobian
exp(-2ρ(tH)). The pairing is bilinear, with the finite contragredient.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.RealCoveringGroups

variable {N : Type*} [MeasurableSpace N] (μ : Measure N)

/-- Change variables in the open cell pairing. The factor a comes from
translation of the first vector, and r is the inverse Jacobian of contraction.

Blueprint: unitary_shimura.open_cell_limit
-/
theorem openCell_rescale (c : N → N) (B : N → N → ℂ) (a s : ℂ) (r : ℝ≥0∞)
    (hc : AEMeasurable c μ) (hd : Measure.map c μ = r • μ)
    (F : N → ℂ) (hF : AEStronglyMeasurable F (Measure.map c μ))
    (h : ∀ n, F (c n) = a * B n (c n)) (ha : a ≠ 0) (hs : a * s = r.toReal) :
    s * (∫ n, F n ∂μ) = ∫ n, B n (c n) ∂μ := by
  apply mul_left_cancel₀ ha
  rw [← mul_assoc, hs, ← integral_const_mul a]
  have he := integral_map hc hF
  rw [hd, integral_smul_measure] at he
  rw [← Complex.real_smul, he]
  exact integral_congr_ae (Eventually.of_forall h)

variable [TopologicalSpace N] [One N]

/-- The open cell limit for a contraction with an integrable majorant.

Blueprint: unitary_shimura.open_cell_limit
-/
theorem openCell_limit (c : ℝ → N → N) (hc : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (B : N → N → ℂ) (hb : ∀ n, ContinuousAt (B n) 1)
    (hm : ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ B n (c t n)) μ)
    (b : N → ℝ) (hi : Integrable b μ)
    (hd : ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖B n (c t n)‖ ≤ b n)
    (s m : ℝ → ℂ) (he : ∀ t, s t * m t = ∫ n, B n (c t n) ∂μ) :
    Tendsto (fun t ↦ s t * m t) atTop (𝓝 (∫ n, B n 1 ∂μ)) := by
  simp_rw [he]
  exact tendsto_integral_filter_of_dominated_convergence b hm hd hi
    (Eventually.of_forall fun n ↦ (hb n).tendsto.comp (hc n))

/-- Vanishing of the infinitesimal coefficients forces the leading integral to vanish.

Blueprint: unitary_shimura.open_cell_limit
-/
theorem openCell_integral_eq_zero
    (c : ℝ → N → N) (hc : ∀ n, Tendsto (fun t ↦ c t n) atTop (𝓝 1))
    (B : N → N → ℂ) (hb : ∀ n, ContinuousAt (B n) 1)
    (hm : ∀ᶠ t in atTop, AEStronglyMeasurable (fun n ↦ B n (c t n)) μ)
    (b : N → ℝ) (hi : Integrable b μ)
    (hd : ∀ᶠ t in atTop, ∀ᵐ n ∂μ, ‖B n (c t n)‖ ≤ b n)
    (s m : ℝ → ℂ) (he : ∀ t, s t * m t = ∫ n, B n (c t n) ∂μ)
    (ha : AnalyticOnNhd ℝ m Set.univ) (a : ℕ → ℂ)
    (hseries : ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun i : ℕ ↦ (t : ℂ) ^ i / (i.factorial : ℂ) * a i) (m t))
    (hz : ∀ i, a i = 0) : (∫ n, B n 1 ∂μ) = 0 := by
  have heq : m = fun _ ↦ 0 := by
    apply ha.eq_of_eventuallyEq (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) (z₀ := 0)
    filter_upwards [hseries] with t ht
    exact ht.unique (by simp [hz])
  have hlim := openCell_limit μ c hc B hb hm b hi hd s m he
  simp only [heq, mul_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Langlands.RealCoveringGroups
