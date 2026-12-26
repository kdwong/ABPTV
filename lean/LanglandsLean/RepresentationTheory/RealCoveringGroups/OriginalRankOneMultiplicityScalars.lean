import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesRankOneEvaluation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteMultiplicityScalars

/-!
# Scalar continuation on original principal-series multiplicities

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
Evaluation at the identity gives the scalar on the original principal
series and the unique meromorphic continuation of each such evaluation.
The positive-real operator is the actual normalized rank-one integral.
-/

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized integral gives the scalar on each absolute-weight summand.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedPrincipalSeries_rankOne_absoluteWeight_scalar
    {E H G A M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
    [AddCommGroup A] [Module ℝ A] [Group M]
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M W) (roots : Finset (A →ₗ[ℝ] ℝ))
    (ν η : A →ₗ[ℝ] ℂ) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (r : ℝ → K) (hπ : r Real.pi ∈ B.comap K.subtype) {κ s : ℝ}
    (hs : 0 < s) (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ) :
    let P := normalizedPrincipalSeries IG B K m logA δ roots ν
    let Q := normalizedPrincipalSeries IG B K m logA δ roots η
    ∀ (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation)
      (F : Representation.IntertwiningMap μ P.toRepresentation)
      (φ : Representation.IntertwiningMap
        (μ.comp (B.comap K.subtype).subtype) (μ₀.comp (B.comap K.subtype).subtype)),
      (∀ v : V, φ v = (F v).val.val (1 : G)) →
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G))) →
      ∀ v : V, v ∈ absoluteRotationWeightSpace μ r (κ + 2 * (n : ℝ)) →
        ((T.comp F) v).val.val (1 : G) =
          rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ v := by
  intro P Q T F φ hφ hT v hv
  rw [normalizedPrincipalSeries_rankOne_integral_evaluation IG B K m logA δ roots
    ν η μ μ₀ r κ s T F φ.toLinearMap hφ hT]
  obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp hv
  rw [← he]
  exact rankOneMultiplicityIntegral_equivariant_weight_pair (B.comap K.subtype) r hπ
    μ μ₀ hs hκ hweights n φ v₁ v₂
      ((mem_rotationWeightSpace μ r _ v₁).mp h₁)
      ((mem_rotationWeightSpace μ r _ v₂).mp h₂)

end Langlands.RealCoveringGroups
