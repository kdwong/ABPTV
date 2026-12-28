import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # A nonnegative continuous function of integral one -/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {L : Type*} [TopologicalSpace L] [CompactSpace L] [T2Space L]
  [MeasurableSpace L] [BorelSpace L] (μ : Measure L)

  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A continuous function vanishing outside a prescribed neighborhood.

Blueprint: harish_chandra.positive_bump
-/
theorem positive_bump {e : L} {U : Set L} (h : U ∈ 𝓝 e) :
    ∃ f : C(L,ℝ), (∀ k, 0 ≤ f k) ∧ (∀ k ∉ U, f k = 0) ∧ (∫ k, f k ∂μ) = 1 := by
  obtain ⟨V,hV,ho,he⟩ := mem_nhds_iff.mp h
  obtain ⟨f,hf,hf',hb⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    (isClosed_singleton (x := e)) (disjoint_singleton_right.mpr (not_not.mpr he))
  have hp : 0 < ∫ k, f k ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun k ↦ (hb k).1)
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
    exact (isOpen_ne_fun f.continuous (continuous_const (y := (0:ℝ)))).measure_pos μ
      ⟨e,by change f e ≠ 0; rw [show f e = 1 from hf' (mem_singleton e)]; exact one_ne_zero⟩
  let a := ∫ k, f k ∂μ
  refine ⟨⟨fun k ↦ f k / a, f.continuous.div_const _⟩,
    fun k ↦ div_nonneg (hb k).1 hp.le, fun k hk ↦ ?_,?_⟩
  · change f k / a = 0
    rw [show f k = 0 from hf (mt (@hV k) hk),zero_div]
  change (∫ k, f k / a ∂μ) = 1
  rw [integral_div]
  exact div_self hp.ne'

end Langlands.HarishChandra.Jacquet
