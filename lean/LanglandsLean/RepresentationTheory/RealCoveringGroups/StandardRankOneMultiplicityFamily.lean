import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteMultiplicityScalars

/-!
# The standard family on the full compact multiplicity space

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The full Cartan multiplicity space and its actual absolute-weight
subrepresentations are retained. Meromorphic equality is interpreted
after evaluation, on punctured neighborhoods of all parameters.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

/-- The analytic definition of the normalized standard rank-one family on the original
compact multiplicity space: meromorphy after evaluation and continuation of the
quarter-rotation-normalized compact integral at every positive real parameter.
The definition contains no condition on its absolute-weight summands or their scalars.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
def IsNormalizedRankOneMultiplicityFamily
    (C : Subgroup K) (r : ℝ → K) (μ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (κ : ℝ)
    (S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))) : Prop :=
  (∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ) ∧
    ∀ (s : ℝ), 0 < s → ∀ φ v,
      (S (s : ℂ) φ) v = rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v

set_option backward.isDefEq.respectTransparency false in
/-- The standard family on the full compact multiplicity space.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedRankOneFamily_absoluteWeight_meromorphic_formula
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S) (n : ℕ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ absoluteRotationWeightSpace μ r (κ + 2 * (n : ℝ))) (z : ℂ) :
    (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
      (fun w ↦ rankOneScalarProduct ((1 + κ : ℝ) : ℂ) w n • φ v) := by
  apply meromorphic_eventuallyEq_of_positive_real (hS.1 φ v)
    ((rankOneScalarProduct_meromorphic _ n).smul (MeromorphicOn.const (φ v)))
  intro s hs
  rw [hS.2 s hs φ v]
  obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
  rw [← he]
  exact rankOneMultiplicityIntegral_equivariant_weight_pair C r hπ μ μ₀ hs hκ
    hweights n φ v₁ v₂ ((mem_rotationWeightSpace μ r _ v₁).mp h₁)
      ((mem_rotationWeightSpace μ r _ v₂).mp h₂)

set_option backward.isDefEq.respectTransparency false in
/-- The standard family on the full compact multiplicity space.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedRankOneFamily_absoluteWeight_ordinary_formula
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S) (n : ℕ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ absoluteRotationWeightSpace μ r (κ + 2 * (n : ℝ))) (z : ℂ)
    (hcont : ContinuousAt (fun w ↦ (S w φ) v) z)
    (hden : ∀ j ∈ Finset.range n, ((1 + κ : ℝ) : ℂ) + 2 * (j : ℂ) + z ≠ 0) :
    (S z φ) v = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ v := by
  have hprod : ContinuousAt
      (fun w : ℂ ↦ rankOneScalarProduct ((1 + κ : ℝ) : ℂ) w n • φ v) z :=
    (continuousAt_rankOneScalarProduct _ z n hden).smul continuousAt_const
  exact tendsto_nhds_unique_of_eventuallyEq
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (hprod.tendsto.mono_left nhdsWithin_le_nhds)
    (normalizedRankOneFamily_absoluteWeight_meromorphic_formula C r hπ μ μ₀ hκ
      hweights S hS n φ v hv z)

end Langlands.RealCoveringGroups
