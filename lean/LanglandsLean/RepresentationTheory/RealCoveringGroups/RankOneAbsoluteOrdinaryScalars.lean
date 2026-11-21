import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteMultiplicityScalars

/-!
# Ordinary values of the normalized rank-one intertwiner

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
Every meromorphic family representing the standard normalized compact
integral has the computed scalar at each ordinary continuous value away
from the displayed denominator hyperplanes. No value at a pole is asserted.
-/

noncomputable section

open MeasureTheory Real Set

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The meromorphic scalar formula gives the actual endomorphism at every ordinary value.
The hypotheses on the given family are its integral characterization and meromorphy,
not its scalar action or the rational identity to be proved.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalized_rankOne_absoluteWeight_ordinary_value
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (C : Subgroup K) [Finite C] (r : ℝ → K) (hπ : r π ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ) :
    let U := absoluteRotationWeightSubrepresentation C μ r hconj (κ + 2 * (n : ℝ))
    let M := Representation.IntertwiningMap U.toRepresentation (μ₀.comp C.subtype)
    ∀ (S : ℂ → Module.End ℂ M),
      (∀ (φ : M) (v : U.toSubmodule), MeromorphicOn (fun z ↦ (S z φ) v) univ) →
      (∀ (s : ℝ), 0 < s → ∀ (φ : M) (v : U.toSubmodule), (S (s : ℂ) φ) v =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
          (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            φ ⟨μ (r t) v,
              rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩)) →
      ∀ (z : ℂ),
        (∀ (φ : M) (v : U.toSubmodule), ContinuousAt (fun w ↦ (S w φ) v) z) →
        (∀ j ∈ Finset.range n, ((1 + κ : ℝ) : ℂ) + 2 * (j : ℂ) + z ≠ 0) →
        S z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1 := by
  intro U M S hS hSreal z hSz hden
  ext φ v
  apply meromorphic_eq_of_positive_real (hS φ v)
    ((rankOneScalarProduct_meromorphic _ n).smul (MeromorphicOn.const (φ v)))
  · intro s hs
    rw [hSreal s hs]
    exact normalized_rankOne_absoluteWeight_integral C r hπ hconj μ μ₀ hs hκ
      hweights n φ v
  · exact hSz φ v
  · exact (continuousAt_rankOneScalarProduct _ z n hden).smul continuousAt_const

end Langlands.RealCoveringGroups
