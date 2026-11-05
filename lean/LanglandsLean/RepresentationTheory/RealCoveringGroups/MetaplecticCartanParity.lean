import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.GroupTheory.Commutator.Basic

/-! # Metaplecticity and the parity of Cartan integers -/

open scoped commutatorElement

namespace Langlands.RealCoveringGroups

variable {D : Type*} [Group D] {x y z : D}

/-- The two endpoint conjugations with opposite signs force the inverted
endpoint to have square one. In particular, a short endpoint at a double
bond has square one.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem sq_eq_one_of_signed_conjugations (hxy : x * y * x⁻¹ = y)
    (hyx : y * x * y⁻¹ = x⁻¹) : x ^ 2 = 1 := by
  have hc : Commute x y := (mul_inv_eq_iff_eq_mul).mp hxy
  have hx : y * x * y⁻¹ = x := (mul_inv_eq_iff_eq_mul).mpr hc.symm
  rw [pow_two]
  exact (congrArg (fun u : D ↦ u * x) (hx.symm.trans hyx)).trans (inv_mul_cancel x)

/-- If the two endpoints invert each other by conjugation and each square
is either one or the same involution, their squares agree. This applies
to the roots at a triple bond.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem sq_eq_sq_of_mutual_inversion (hxy : x * y * x⁻¹ = y⁻¹)
    (hyx : y * x * y⁻¹ = x⁻¹) (hx : x ^ 2 = 1 ∨ x ^ 2 = z)
    (hy : y ^ 2 = 1 ∨ y ^ 2 = z) (hz : z ^ 2 = 1) : x ^ 2 = y ^ 2 := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hz)
  have hs : ∀ u : D, u ^ 2 = 1 ∨ u ^ 2 = z → (u ^ 2)⁻¹ = u ^ 2 := by
    intro u hu
    rcases hu with hu | hu
    · rw [hu, inv_one]
    · rw [hu, hzi]
  have h₁ : ⁅x, y⁆ = y ^ 2 := by
    change (x * y * x⁻¹) * y⁻¹ = _
    rw [hxy, ← mul_inv_rev, ← pow_two, hs y hy]
  have h₂ : ⁅y, x⁆ = x ^ 2 := by
    change (y * x * y⁻¹) * x⁻¹ = _
    rw [hyx, ← mul_inv_rev, ← pow_two, hs x hx]
  rw [← h₂, ← commutatorElement_inv, h₁, hs y hy]

end Langlands.RealCoveringGroups
