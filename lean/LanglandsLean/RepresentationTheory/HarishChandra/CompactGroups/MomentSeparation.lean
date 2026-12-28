import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveMoments

/-! # Separation by weighted integrals near a common zero set -/

noncomputable section

open MeasureTheory Set

namespace Langlands.HarishChandra.Jacquet

variable {L : Type*} [TopologicalSpace L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] (μ : Measure L)
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Vanishing of all affine moments precludes a strictly positive lower bound.

Blueprint: harish_chandra.moment_separation
-/
theorem moment_separation (e : L) (F p : L → ℝ) (hf : Continuous F) (hc : Continuous p)
    (hp : ∀ x, 0 ≤ p x) (he : p e = 0)
    (hm : ∀ δ B : ℝ, 0 < δ → 0 < B → ∀ n : ℕ,
      (∫ x, F x * (1 + (δ - p x) / B) ^ n ∂μ) = 0) :
    ¬ ∀ x, 0 < F x + p x := by
  intro h
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn ⟨e,mem_univ _⟩ (hf.add hc).continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn ⟨e,mem_univ _⟩ hc.continuousOn
  let δ := F a + p a
  let B := 1 + p b
  let w := fun x ↦ 1 + (δ - p x) / B
  have hw : Continuous w := continuous_const.add ((continuous_const.sub hc).div_const _)
  have hδ : 0 < δ := h a
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (hp _)
  have hn (x) : 0 ≤ w x := by
    have hl : p x ≤ p b := hb (mem_univ x)
    have h' : -1 ≤ (δ - p x) / B := (le_div_iff₀ hB).mpr (by unfold B;linarith)
    exact neg_le_iff_add_nonneg'.mp h'
  have h' : w e ≤ 1 := by
    refine positive_moments μ w hw hn ?_ e
    intro n
    have hi : Integrable (fun x ↦ w x ^ n) μ := (hw.pow n).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
    have hj : Integrable (fun x ↦ F x * w x ^ n) μ := (hf.mul (hw.pow n)).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
    calc
      _ ≤ ∫ x, w x ^ n + (F x * w x ^ n) / B ∂μ := by
        refine integral_mono ((hw.pow (n+1)).integrable_of_hasCompactSupport (.of_compactSpace _))
          (hi.add (hj.div_const B)) fun x ↦ ?_
        have hx : δ ≤ F x + p x := ha (mem_univ x)
        have hs : w x ≤ 1 + F x / B :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hB.le)
        change w x ^ (n+1) ≤ w x ^ n + F x * w x ^ n / B
        rw [pow_succ',← div_mul_eq_mul_div,← one_add_mul]
        exact mul_le_mul_of_nonneg_right hs (pow_nonneg (hn x) n)
      _ = ∫ x, w x ^ n ∂μ := by
        have hz : (∫ x, F x * w x ^ n ∂μ) = 0 := hm δ B hδ hB n
        rw [integral_add hi (hj.div_const B),integral_div,hz,zero_div,add_zero]
  unfold w at h'
  rw [he,sub_zero] at h'
  exact (lt_add_of_pos_right 1 (div_pos hδ hB)).not_ge h'

end Langlands.HarishChandra.Jacquet
