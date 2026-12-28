import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Real.Basic

/-! # Torsion and real vector groups -/

namespace Langlands.RealCoveringGroups

/-- A homomorphism to a real vector group vanishes on every element of
order dividing two.

Blueprint: unitary_shimura.original_distinguished_principal_series
-/
theorem vectorGroupHom_eq_one_of_sq_eq_one {M V : Type*} [Monoid M] [AddCommGroup V]
    [Module ℝ V] (f : M →* Multiplicative V) {x : M} (h : x ^ 2 = 1) : f x = 1 := by
  let : IsAddTorsionFree V := .of_isTorsionFree ℝ V
  exact sq_eq_one.mp (by rw [← map_pow, h, map_one])

end Langlands.RealCoveringGroups
