import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitExtensionModular
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The half-modular character of the original parabolic group

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open MeasureTheory Topology
open scoped ContDiff Manifold NNReal

namespace Langlands.RealCoveringGroups

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P]

/-- The positive square root of the Haar modular character, with values in
the units of the complex numbers.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
def halfModularCharacter : P →* ℂˣ :=
  (Complex.ofRealHom.toMonoidHom.comp
    (NNReal.toRealHom.toMonoidHom.comp
      (NNReal.sqrtHom.toMonoidHom.comp (Measure.modularCharacter (G := P))))).toHomUnits

/-- Evaluation of the character in complex scalars is the positive square
root of the modular character.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
@[simp] theorem halfModularCharacter_coe (p : P) :
    ((halfModularCharacter p : ℂˣ) : ℂ) = (Real.sqrt (Measure.modularCharacter p : ℝ) : ℂ) :=
  congrArg Complex.ofReal Real.coe_sqrt

variable [T2Space P] [SecondCountableTopology P]

/-- The normalizing character is continuous for the original group topology.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem continuous_halfModularCharacter : Continuous (halfModularCharacter : P → ℂˣ) := by
  apply Units.isOpenEmbedding_val.continuous_iff.mpr
  change Continuous (fun p : P ↦ ((halfModularCharacter p : ℂˣ) : ℂ))
  simp only [halfModularCharacter_coe]
  exact Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp continuous_modularCharacter))

/-- The normalizing character is trivial on every continuous image of a
compact group in the parabolic group.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem halfModularCharacter_eq_one_of_compact
    {C : Type*} [Group C] [TopologicalSpace C] [CompactSpace C]
    (j : C →* P) (hj : Continuous j) (c : C) : halfModularCharacter (j c) = 1 := by
  let m := (Measure.modularCharacter (G := P)).comp j
  have hm : Continuous m := continuous_modularCharacter.comp hj
  obtain ⟨M, hM⟩ := (isCompact_range hm).bddAbove
  have hle (a : C) : m a ≤ 1 := by
    by_contra! ha
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M ha
    apply hn.not_ge
    exact hM ⟨a ^ n, map_pow m a n⟩
  have hmul : m c * m c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have he : m c = 1 := le_antisymm (hle c) (by
    calc
      1 = m c * m c⁻¹ := hmul.symm
      _ ≤ m c * 1 := mul_le_mul_of_nonneg_left (hle c⁻¹) zero_le
      _ = m c := mul_one _)
  apply Units.ext
  change Measure.modularCharacter (j c) = 1 at he
  simp only [halfModularCharacter_coe, he, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one,
    Units.val_one]

/-- The normalizing character of a finite-dimensional real Lie group is
smooth for the actual units manifold on the target.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem contMDiff_halfModularCharacter
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H P] [LieGroup I ∞ P] :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (halfModularCharacter : P →* ℂˣ) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom _ continuous_halfModularCharacter

end Langlands.RealCoveringGroups
