import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Differentiability orders for real and complex Lie groups -/

open scoped ContDiff

namespace ENat.LEInfty

/-- Over an $\mathbb R$-like normed field, the order required for a Lie derivative
of admissible order $n$ is at most smooth order. -/
theorem minSmoothness_le_infty {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {n : ℕ∞ω} [ENat.LEInfty n] :
    minSmoothness 𝕜 n ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out

end ENat.LEInfty

namespace Langlands.RealCoveringGroups

/-- Lie differentiation preserves finite differentiability order over a real-like field.

Blueprint: unitary_shimura.lie_differentiability_orders
-/
instance finiteLieDerivativeOrder {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {n : ℕ∞ω} [ENat.LEInfty n] :
    ENat.LEInfty (minSmoothness 𝕜 n) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩

/-- A smooth Lie group has the differentiability required for its Lie algebra. -/
instance (priority := 90) lieGroupForLieDerivative {𝕜 E H G : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] : LieGroup I (minSmoothness 𝕜 3) G :=
  LieGroup.of_le ENat.LEInfty.minSmoothness_le_infty

end Langlands.RealCoveringGroups
