import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesRankOneEvaluation

/-!
# The standard family under original Frobenius reciprocity

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The full Cartan multiplicity space and its actual absolute-weight
subrepresentations are retained. Meromorphic equality is interpreted
after evaluation, on punctured neighborhoods of all parameters.
-/

noncomputable section

open Set
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The standard family under original Frobenius reciprocity.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem isNormalizedRankOneMultiplicityFamily_of_original_integrals
    {E H G A M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup IG ∞ G]
    [AddCommGroup A] [Module ℝ A] [Group M]
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M W) (roots : Finset (A →ₗ[ℝ] ℝ))
    (ν η : ℝ → A →ₗ[ℝ] ℂ) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (r : ℝ → K) (κ : ℝ) :
    let P := fun s ↦ normalizedPrincipalSeries IG B K m logA δ roots (ν s)
    let Q := fun s ↦ normalizedPrincipalSeries IG B K m logA δ roots (η s)
    let Mμ := Representation.IntertwiningMap
      (μ.comp (B.comap K.subtype).subtype) (μ₀.comp (B.comap K.subtype).subtype)
    ∀ (T : ∀ s : ℝ, 0 < s →
        Representation.IntertwiningMap (P s).toRepresentation (Q s).toRepresentation),
      (∀ (s : ℝ) (hs : 0 < s) (f : (P s).toSubmodule) (u : K),
        (T s hs f).val.val (u : G) =
          (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              f.val.val ((r t * u : K) : G))) →
      ∀ (S : ℂ → Module.End ℂ Mμ),
        (∀ (φ : Mμ) (v : V), MeromorphicOn (fun z ↦ (S z φ) v) univ) →
        (∀ (s : ℝ) (hs : 0 < s) (φ : Mμ),
          ∃ F : Representation.IntertwiningMap μ (P s).toRepresentation,
            (∀ v : V, φ v = (F v).val.val (1 : G)) ∧
            ∀ v : V, (S (s : ℂ) φ) v = (((T s hs).comp F) v).val.val (1 : G)) →
        IsNormalizedRankOneMultiplicityFamily (B.comap K.subtype) r μ μ₀ κ S := by
  intro P Q Mμ T hT S hmer hF
  refine ⟨hmer, ?_⟩
  intro s hs φ v
  obtain ⟨F, hφ, hcomp⟩ := hF s hs φ
  rw [hcomp]
  exact normalizedPrincipalSeries_rankOne_integral_evaluation IG B K m logA δ roots
    (ν s) (η s) μ μ₀ r κ s (T s hs) F φ.toLinearMap hφ (hT s hs) v

end Langlands.RealCoveringGroups
