import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Algebra.Tower

/-! # Products of quadratic factors -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Casimir

variable {𝕜 V : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Product of the factors $T^2+r$.

Blueprint: harish_chandra.quadratic_product
-/
def quadraticProduct (T : End 𝕜 V) (L : List ℝ) : End 𝕜 V :=
  (L.map fun r ↦ T*T + (algebraMap ℝ 𝕜 r) • (1 : End 𝕜 V)).prod

end Langlands.HarishChandra.Casimir
