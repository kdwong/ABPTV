import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Right invariance of Haar measure on a compact group -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.RealCoveringGroups

/-- On a second-countable compact Hausdorff group, the left Haar measure
is also right invariant.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isMulRightInvariant_haar_of_compact
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] :
    (Measure.haar : Measure K).IsMulRightInvariant := by
  let μ : Measure K := Measure.haar
  refine ⟨fun k ↦ ?_⟩
  have h := Measure.map_right_mul_eq_modularCharacterFun_smul μ k
  have hu := congrArg (fun ν : Measure K ↦ ν Set.univ) h
  rw [Measure.map_apply (measurable_mul_const k) MeasurableSet.univ,
    Set.preimage_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hu
  have hpos := isOpen_univ.measure_pos μ Set.univ_nonempty
  have hscalar : (Measure.modularCharacterFun k : ℝ≥0∞) = 1 := by
    apply (ENNReal.mul_left_inj (ne_of_gt hpos) (measure_ne_top μ Set.univ)).mp
    rw [one_mul, ← hu]
  have hscalar' : Measure.modularCharacterFun k = 1 := by
    exact ENNReal.coe_injective (hscalar.trans ENNReal.coe_one.symm)
  rw [h, hscalar', one_smul]

end Langlands.RealCoveringGroups
