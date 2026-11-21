import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation

/-!
# Meromorphic scalar action on the absolute-weight multiplicity summands

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The assertion constructs a meromorphic continuation of the actual normalized
compact integral on every pair of opposite weights, and proves its uniqueness.
The scalar formula is a conclusion, not a hypothesis on the continuing family.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Langlands.RealCoveringGroups

/-- The normalized compact integral on an equivariant map has the unique meromorphic
continuation prescribed by the finite product of Lemma 13.13.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_meromorphic_rankOneMultiplicityIntegral
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v₁ v₂ : V)
    (hp : ∀ t : ℝ, μ (r t) v₁ =
      Complex.exp ((((κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₁)
    (hm : ∀ t : ℝ, μ (r t) v₂ =
      Complex.exp (((-(κ + 2 * (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₂) :
    ∃ f : ℂ → W, MeromorphicOn f univ ∧
      (∀ s : ℝ, 0 < s → f (s : ℂ) =
        rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap (v₁ + v₂)) ∧
      (∀ z : ℂ, f z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ (v₁ + v₂)) ∧
      ∀ g : ℂ → W, MeromorphicOn g univ →
        (∀ s : ℝ, 0 < s → g (s : ℂ) =
          rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap (v₁ + v₂)) →
        ∀ z : ℂ, g =ᶠ[𝓝[≠] z] f := by
  let f (z : ℂ) : W := rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ (v₁ + v₂)
  have hf : MeromorphicOn f univ :=
    (rankOneScalarProduct_meromorphic _ n).smul (MeromorphicOn.const (φ (v₁ + v₂)))
  have hreal (s : ℝ) (hs : 0 < s) : f (s : ℂ) =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap (v₁ + v₂) :=
    (rankOneMultiplicityIntegral_equivariant_weight_pair C r hπ μ μ₀ hs hκ hweights
      n φ v₁ v₂ hp hm).symm
  refine ⟨f, hf, hreal, fun _ ↦ rfl, ?_⟩
  intro g hg hgreal
  apply meromorphic_eventuallyEq_of_positive_real hg hf
  intro s hs
  exact (hgreal s hs).trans (hreal s hs).symm

end Langlands.RealCoveringGroups
