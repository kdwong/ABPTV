import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity of an integral weighted near a strict maximum -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

/-- On a compact space with a measure positive on nonempty open sets,
a continuous function positive at the unique maximum of a nonnegative
continuous weight has positive integral against a sufficiently high
power of that weight.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_integral_pow_mul_pos_of_peak
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (x₀ : X) (q f : X → ℝ) (hq : Continuous q) (hf : Continuous f)
    (hq₀ : ∀ x, 0 ≤ q x) (hqx : q x₀ = 1) (hpeak : ∀ x ≠ x₀, q x < 1)
    (hfx : 0 < f x₀) :
    ∃ n : ℕ, 0 < ∫ x, (q x)^n * f x ∂μ := by
  let δ := f x₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hxδ : δ < f x₀ := by dsimp [δ]; linarith
  let S := {x | f x ≤ δ}
  have hS : IsCompact S := (isClosed_le hf continuous_const).isCompact
  have hsep : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ x ∈ S, q x ≤ a := by
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne hq.continuousOn
      have hxx : x ≠ x₀ := by
        rintro rfl
        exact (not_le_of_gt hxδ) hx
      exact ⟨q x, hq₀ x, hpeak x hxx, fun y hy ↦ hmax hy⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha₀, ha₁, ha⟩ := hsep
  let b := (1 + a) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb₀ : 0 < b := ha₀.trans_lt hab
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let U := {x | b < q x ∧ δ < f x}
  have hU : IsOpen U := (isOpen_lt continuous_const hq).inter (isOpen_lt continuous_const hf)
  have hxU : x₀ ∈ U := ⟨by rwa [hqx], hxδ⟩
  have hUpos : 0 < μ.real U := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hU.measure_pos μ ⟨x₀, hxU⟩, measure_lt_top μ U⟩
  obtain ⟨xmin, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨x₀, mem_univ x₀⟩ hf.continuousOn
  let M := |f xmin| + 1
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_add_of_nonneg_right zero_le_one)
  have hbound (x : X) : -M ≤ f x := by
    have h : f xmin ≤ f x := hmin (mem_univ x)
    have h' := neg_abs_le (f xmin)
    dsimp [M]
    linarith
  let A := μ.real univ * M
  let B := μ.real U * δ
  have hB : 0 < B := mul_pos hUpos hδ
  have hratio : a / b < 1 := (div_lt_one hb₀).mpr hab
  have hlim : Tendsto (fun n : ℕ ↦ A * (a / b)^n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha₀ hb₀.le) hratio).const_mul A
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 B hB).exists
  have hbn : 0 < b^n := pow_pos hb₀ _
  have hsign : A * a^n < B * b^n := by
    have h := mul_lt_mul_of_pos_right hn hbn
    rwa [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ hbn.ne'] at h
  let L (x : X) := U.indicator (fun _ ↦ b^n * δ) x - a^n * M
  have hLi : Integrable L μ :=
    ((integrable_const _).indicator hU.measurableSet).sub (integrable_const _)
  have hF : Integrable (fun x ↦ (q x)^n * f x) μ :=
    ((hq.pow n).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : X) : L x ≤ (q x)^n * f x := by
    by_cases hx : x ∈ U
    · rw [show L x = b^n * δ - a^n * M by simp [L, indicator_of_mem hx]]
      have h1 : b^n ≤ (q x)^n := pow_le_pow_left₀ hb₀.le hx.1.le n
      have h2 := mul_le_mul h1 hx.2.le hδ.le (pow_nonneg (hq₀ x) _)
      exact (sub_le_self _ (mul_nonneg (pow_nonneg ha₀ _) hM)).trans h2
    · rw [show L x = -(a^n * M) by simp [L, indicator_of_notMem hx]]
      by_cases hfx' : 0 ≤ f x
      · exact (neg_nonpos.mpr (mul_nonneg (pow_nonneg ha₀ _) hM)).trans
          (mul_nonneg (pow_nonneg (hq₀ x) _) hfx')
      · have hqxa : q x ≤ a := ha x ((lt_of_not_ge hfx').le.trans hδ.le)
        have hqa : (q x)^n ≤ a^n := pow_le_pow_left₀ (hq₀ x) hqxa n
        calc
          -(a^n * M) ≤ -((q x)^n * M) := neg_le_neg (mul_le_mul_of_nonneg_right hqa hM)
          _ = (q x)^n * -M := (mul_neg _ _).symm
          _ ≤ (q x)^n * f x := mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (hq₀ x) _)
  refine ⟨n, lt_of_lt_of_le ?_ (integral_mono hLi hF hpoint)⟩
  rw [show (∫ x, L x ∂μ) = B * b^n - A * a^n by
    unfold L
    rw [integral_sub ((integrable_const _).indicator hU.measurableSet) (integrable_const _),
      integral_indicator_const _ hU.measurableSet, integral_const]
    simp only [smul_eq_mul, A, B]
    ring]
  exact sub_pos.mpr hsign

end Langlands.RealCoveringGroups
