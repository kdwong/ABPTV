import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Bi-invariant Haar probability on a compact group -/

noncomputable section

open MeasureTheory Measure Set TopologicalSpace

namespace Langlands.RealCoveringGroups

/-- The normalized Haar measure requires no connectedness assumption.

Blueprint: unitary_shimura.compact_probability
-/
theorem compact_probability (C : Type*) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [T2Space C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C] :
    ∃ μ : Measure C, IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
      μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant := by
  let A : PositiveCompacts C := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := haarMeasure A
  have hp : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  refine ⟨μ,hp,inferInstance,inferInstance,⟨fun k ↦ ?_⟩⟩
  have : IsProbabilityMeasure (μ.map (· * k)) :=
    isProbabilityMeasure_map (measurable_mul_const k).aemeasurable
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

end Langlands.RealCoveringGroups
