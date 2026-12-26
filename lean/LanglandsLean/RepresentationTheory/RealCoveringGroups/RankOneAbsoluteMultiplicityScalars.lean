import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarContinuation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneScalarFormula

/-!
# The normalized rank-one operator on the actual absolute-weight multiplicity space

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The domain is the existing space of representation intertwiners from the
Cartan subrepresentation on the absolute-weight subspace to the original
inducing space. Every such map extends to the ambient compact representation.
The meromorphic family is constructed as a continuation of its integral;
the finite scalar product is proved as its value, not assumed as a defining property.
-/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized integral acts by the indicated scalar on every map from the
absolute-weight Cartan subrepresentation. No extension of the given map is assumed.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalized_rankOne_absoluteWeight_integral
    (C : Subgroup K) [Finite C] (r : ℝ → K) (hπ : r π ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    {s κ : ℝ} (hs : 0 < s)
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℕ) :
    let U := absoluteRotationWeightSubrepresentation C μ r hconj (κ + 2 * (n : ℝ))
    ∀ (φ : Representation.IntertwiningMap U.toRepresentation (μ₀.comp C.subtype))
      (v : U.toSubmodule),
      (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
        (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          φ ⟨μ (r t) v, rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩) =
      rankOneScalarProduct ((1 + κ : ℝ) : ℂ) (s : ℂ) n • φ v := by
  intro U φ v
  obtain ⟨Φ, hΦ⟩ := exists_intertwiningMap_extension (μ.comp C.subtype)
    (μ₀.comp C.subtype) U φ
  have hpointwise (t : ℝ) :
      φ ⟨μ (r t) v, rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩ =
        Φ (μ (r t) v) := (hΦ _).symm
  simp_rw [hpointwise]
  change rankOneMultiplicityIntegral r μ μ₀ κ s Φ.toLinearMap (v : V) = _
  obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp v.property
  have hp := (mem_rotationWeightSpace μ r (κ + 2 * (n : ℝ)) v₁).mp h₁
  have hm := (mem_rotationWeightSpace μ r (-(κ + 2 * (n : ℝ))) v₂).mp h₂
  have h := rankOneMultiplicityIntegral_equivariant_weight_pair C r hπ μ μ₀ hs hκ
    hweights n Φ v₁ v₂ hp hm
  rw [he, hΦ v] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The normalized rank-one operator on the actual multiplicity space exists meromorphically
and has the scalar of (13.14). Every meromorphic continuation of its defining integral agrees
with this family on a punctured neighborhood of each parameter, after every evaluation.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_normalized_rankOne_absoluteWeight_intertwiner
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
    ∃ T : ℂ → Module.End ℂ M,
      (∀ (φ : M) (v : U.toSubmodule), MeromorphicOn (fun z ↦ (T z φ) v) univ) ∧
      (∀ (s : ℝ), 0 < s → ∀ (φ : M) (v : U.toSubmodule), (T (s : ℂ) φ) v =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
          (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            φ ⟨μ (r t) v,
              rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩)) ∧
      (∀ z : ℂ, T z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1) ∧
      ∀ S : ℂ → Module.End ℂ M,
        (∀ (φ : M) (v : U.toSubmodule), MeromorphicOn (fun z ↦ (S z φ) v) univ) →
        (∀ (s : ℝ), 0 < s → ∀ (φ : M) (v : U.toSubmodule), (S (s : ℂ) φ) v =
          (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
            (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              φ ⟨μ (r t) v,
                rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩)) →
        ∀ (φ : M) (v : U.toSubmodule) (z : ℂ),
          (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z] (fun w ↦ (T w φ) v) := by
  intro U M
  let T (z : ℂ) : Module.End ℂ M := rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1
  have heval (z : ℂ) (φ : M) (v : U.toSubmodule) :
      (T z φ) v = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ v := by
    rfl
  have hmer (φ : M) (v : U.toSubmodule) :
      MeromorphicOn (fun z ↦ (T z φ) v) univ :=
    (rankOneScalarProduct_meromorphic _ n).smul (MeromorphicOn.const (φ v))
  have hreal (s : ℝ) (hs : 0 < s) (φ : M) (v : U.toSubmodule) :
      (T (s : ℂ) φ) v =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π / 2)))
          (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            φ ⟨μ (r t) v,
              rotation_apply_mem_absoluteRotationWeightSpace μ r _ t v v.property⟩) := by
    rw [heval]
    exact (normalized_rankOne_absoluteWeight_integral C r hπ hconj μ μ₀ hs hκ
      hweights n φ v).symm
  refine ⟨T, hmer, hreal, fun _ ↦ rfl, ?_⟩
  intro S hS hSreal φ v
  apply meromorphic_eventuallyEq_of_positive_real (hS φ v) (hmer φ v)
  intro s hs
  exact (hSreal s hs φ v).trans (hreal s hs φ v).symm

end Langlands.RealCoveringGroups
