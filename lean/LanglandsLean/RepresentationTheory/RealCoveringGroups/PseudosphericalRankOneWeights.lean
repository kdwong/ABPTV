import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential

/-!
# The minimal weights of the original pseudospherical compact extension

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The original level bound, the four-pi period, and the actual two-pi action
give the two minimal character possibilities. The character decomposition
used in the scalar comparison is consequently a theorem, not an additional
representation-theoretic assumption.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original pseudospherical level condition supplies the minimal rotation weights.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_pseudospherical_rankOne_minimal_weights
    {E H K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W) (μ₀ : Representation ℂ K W)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (h2 : r (2 * Real.pi) = 1 ∨ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w) :
    ∃ κ : ℝ, (κ = 0 ∨ κ = 1 / 2) ∧
      ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
        (∀ t : ℝ, μ₀ (r t) w₁ =
          Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
        ∀ t : ℝ, μ₀ (r t) w₂ =
          Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂ := by
  rcases h2 with h2 | h2
  · refine ⟨0, Or.inl rfl, ?_⟩
    exact exists_pseudospherical_rotation_weight_decomposition hW μ₀ hμ₀ r hs h0
      hadd h4 hlevel 0 (Or.inl ⟨rfl, h2⟩)
  · refine ⟨1 / 2, Or.inr rfl, ?_⟩
    exact exists_pseudospherical_rotation_weight_decomposition hW μ₀ hμ₀ r hs h0
      hadd h4 hlevel (1 / 2) (Or.inr ⟨rfl, h2⟩)

end Langlands.RealCoveringGroups
