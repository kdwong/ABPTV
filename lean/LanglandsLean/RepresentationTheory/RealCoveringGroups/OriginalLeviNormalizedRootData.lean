import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction

/-! # Normalized root data for the restricted Levi rotation -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- A normalized rotation supplies the compact differential condition for
its rank-one homomorphism.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isNormalizedRootHom_of_normalizedRotation
    {E F G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [ChartedSpace F K] [LieGroup (Chart F) ∞ K] [CompactSpace K]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    (i : K →* G) (hi : ContMDiff (Chart F) (Chart E) ∞ i)
    (θ : MulAut G) (hs : ContMDiff (Chart E) (Chart E) ∞ θ)
    (hsi : ContMDiff (Chart E) (Chart E) ∞ θ.symm)
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart E) G)
    (hφ : φ ≠ 0) (hH : φ sl2H ∈ a)
    (hE : φ sl2E ∈ weightSpace (GroupLieAlgebra (Chart E) G) (α.1 : a → ℝ))
    (hθ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hs hsi (φ X))
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := Chart E) (IK := Chart F) i φ r) :
    IsNormalizedRootHom (IG := Chart E) (IC := Chart F) a i θ hs hsi α φ :=
  ⟨hi, hφ, hH, hE, ⟨rootCompactGenerator (I := Chart F) r hr.2.1,
    hr.mfderiv_rootCompactGenerator hi⟩, hθ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The normalization of a lifted rotation follows from its smoothness
and its pointwise equality under projection with the original rotation.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isNormalizedRootRotation_of_smooth_lift
    {E F F' G K K' : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [ChartedSpace F K] [ChartedSpace F' K']
    (i : K →* G) (j : K' →* K) (hj : Function.Injective j)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart E) G)
    (r : ℝ → K) (r' : ℝ → K') (hs : ContMDiff (Chart ℝ) (Chart F') ∞ r')
    (he : ∀ t, j (r' t) = r t)
    (hr : IsNormalizedRootRotation (IG := Chart E) (IK := Chart F) i φ r) :
    IsNormalizedRootRotation (IG := Chart E) (IK := Chart F') (i.comp j) φ r' := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · apply hj
    rw [he, hr.2.1, map_one]
  · intro s t
    apply hj
    rw [map_mul, he, he, he, hr.2.2.1]
  · have hcurve : (fun t ↦ i.comp j (r' t)) = fun t ↦ i (r t) :=
      funext fun t ↦ congrArg i (he t)
    rw [hcurve]
    exact hr.2.2.2

end Langlands.RealCoveringGroups
