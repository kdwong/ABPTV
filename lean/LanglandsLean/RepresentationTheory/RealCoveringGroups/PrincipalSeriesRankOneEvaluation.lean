import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars

/-!
# Evaluation of the original principal-series rank-one integral on multiplicities

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The principal series and its compact action are the existing original objects.
For every compact intertwiner, evaluation at the identity converts the actual
rank-one integral into the integral on the compact multiplicity map. This is
the comparison under compact Frobenius reciprocity, with its quarter rotation.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Literal evaluation at the identity identifies the original normalized principal-series
kernel with the normalized integral on its compact multiplicity map.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedPrincipalSeries_rankOne_integral_evaluation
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
    (r : ℝ → K) (κ s : ℝ) :
    let P := normalizedPrincipalSeries IG B K m logA δ roots ν
    let Q := normalizedPrincipalSeries IG B K m logA δ roots η
    ∀ (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation)
      (F : Representation.IntertwiningMap μ P.toRepresentation) (φ : V →ₗ[ℂ] W),
      (∀ v : V, φ v = (F v).val.val (1 : G)) →
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G))) →
      ∀ v : V, ((T.comp F) v).val.val (1 : G) =
        rankOneMultiplicityIntegral r μ μ₀ κ s φ v := by
  intro P Q T F φ hφ hT v
  have hF (t : ℝ) : (F v).val.val ((r t : K) : G) = φ (μ (r t) v) := by
    rw [hφ]
    have h := Representation.IntertwiningMap.isIntertwining μ P.toRepresentation F (r t) v
    have he := congrArg (fun f : P.toSubmodule ↦ f.val.val (1 : G)) h
    change (F (μ (r t) v)).val.val 1 = (F v).val.val (1 * ((r t : K) : G)) at he
    simpa only [one_mul] using he.symm
  have he := hT (F v) (1 : K)
  simp only [Subgroup.coe_one, mul_one] at he
  change (T (F v)).val.val (1 : G) = _
  rw [he]
  simp_rw [hF]
  rfl

end Langlands.RealCoveringGroups
