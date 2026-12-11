import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Differentiability orders for real and complex Lie groups -/

open scoped ContDiff

namespace Langlands.RealCoveringGroups

/-- Lie differentiation preserves finite differentiability order over a real-like field.

Blueprint: unitary_shimura.lie_differentiability_orders
-/
instance finiteLieDerivativeOrder {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {n : ℕ∞ω} [ENat.LEInfty n] :
    ENat.LEInfty (minSmoothness 𝕜 n) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

end Langlands.RealCoveringGroups
