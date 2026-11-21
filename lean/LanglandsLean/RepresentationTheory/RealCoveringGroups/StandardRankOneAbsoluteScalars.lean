import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily

/-!
# The scalar formula on actual absolute-weight multiplicities

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The full Cartan multiplicity space and its actual absolute-weight
subrepresentations are retained. Meromorphic equality is interpreted
after evaluation, on punctured neighborhoods of all parameters.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The scalar formula on actual absolute-weight multiplicities.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem normalizedStandardRankOne_absoluteWeight_scalar_formula
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (C : Subgroup K) [Finite C] (r : ℝ → K) (hπ : r Real.pi ∈ C)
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
    (S : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S) (n : ℕ) :
    let U := absoluteRotationWeightSubrepresentation C μ r hconj (κ + 2 * (n : ℝ))
    let H := Representation.IntertwiningMap U.toRepresentation (μ₀.comp C.subtype)
    ∃ R : ℂ → Module.End ℂ H,
      (∀ (φ : H) (v : U.toSubmodule), MeromorphicOn (fun z ↦ (R z φ) v) univ) ∧
      (∀ (s : ℝ), 0 < s → ∀ (φ : H)
        (Φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)),
        (∀ u : U.toSubmodule, Φ u = φ u) →
        ∀ v : U.toSubmodule, (R (s : ℂ) φ) v = (S (s : ℂ) Φ) v) ∧
      (∀ z : ℂ, R z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1) ∧
      (n = 0 → ∀ z : ℂ, R z = 1) ∧
      (0 < n → ∀ z : ℂ, R z =
        (∏ j ∈ Finset.range (⌊(κ + 2 * (n : ℝ) - 1) / 2⌋₊ + 1),
          ((((κ + 2 * (n : ℝ) - 1 - 2 * (j : ℝ)) : ℝ) : ℂ) - z) /
            ((((κ + 2 * (n : ℝ) - 1 - 2 * (j : ℝ)) : ℝ) : ℂ) + z)) • 1) ∧
      ∀ (φ : H)
        (Φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)),
        (∀ u : U.toSubmodule, Φ u = φ u) →
        ∀ (v : U.toSubmodule) (z : ℂ),
          (fun w ↦ (S w Φ) v) =ᶠ[𝓝[≠] z] (fun w ↦ (R w φ) v) := by
  intro U H
  let R (z : ℂ) : Module.End ℂ H := rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1
  have heval (z : ℂ) (φ : H) (v : U.toSubmodule) :
      (R z φ) v = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • φ v := by rfl
  have hmer (φ : H) (v : U.toSubmodule) :
      MeromorphicOn (fun z ↦ (R z φ) v) univ :=
    (rankOneScalarProduct_meromorphic _ n).smul (MeromorphicOn.const (φ v))
  have hreal (s : ℝ) (hs : 0 < s) (φ : H)
      (Φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
      (hΦ : ∀ u : U.toSubmodule, Φ u = φ u) (v : U.toSubmodule) :
      (R (s : ℂ) φ) v = (S (s : ℂ) Φ) v := by
    rw [heval, hS.2 s hs Φ v]
    obtain ⟨v₁, h₁, v₂, h₂, he⟩ := Submodule.mem_sup.mp v.property
    have hp := (mem_rotationWeightSpace μ r (κ + 2 * (n : ℝ)) v₁).mp h₁
    have hm := (mem_rotationWeightSpace μ r (-(κ + 2 * (n : ℝ))) v₂).mp h₂
    have h := rankOneMultiplicityIntegral_equivariant_weight_pair C r hπ μ μ₀ hs hκ
      hweights n Φ v₁ v₂ hp hm
    rw [he, hΦ v] at h
    exact h.symm
  refine ⟨R, hmer, hreal, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rintro rfl z
    simp [R]
  · intro hn z
    have habs : |κ| < 1 := by rcases hκ with rfl | rfl | rfl <;> norm_num
    rw [show R z = rankOneScalarProduct ((1 + κ : ℝ) : ℂ) z n • 1 from rfl]
    rw [rankOneScalarProduct_descending (abs_lt.mp habs).1 (abs_lt.mp habs).2 n hn]
  · intro φ Φ hΦ v z
    apply meromorphic_eventuallyEq_of_positive_real (hS.1 Φ v) (hmer φ v)
    intro s hs
    exact (hreal s hs φ Φ hΦ v).symm

end Langlands.RealCoveringGroups
