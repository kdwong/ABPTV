import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Conjugation and reversal of petite quarter operators

The polynomial in the quarter rotation that recovers the differential
is equivariant for conjugation and odd under reversal on genuine rotations.

Home node: `unitary_shimura.petite_rotation_differential`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The infinitesimal operator prescribed by the action of a quarter rotation.

Blueprint: unitary_shimura.petite_rotation_differential
-/
def petiteQuarterDifferentialOperator (q : Rˣ) : R :=
  ((Real.sqrt 2 : ℂ) / 2) • ((q : R) - (↑q⁻¹ : R)) - (1 / 2 : ℂ) • (q : R) ^ 2

/-- The prescription commutes with conjugation by a unit.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem petiteQuarterDifferentialOperator_conj (u q : Rˣ) :
    petiteQuarterDifferentialOperator (u * q * u⁻¹) =
      (u : R) * petiteQuarterDifferentialOperator q * (↑u⁻¹ : R) := by
  have hInv : (u * q * u⁻¹)⁻¹ = u * q⁻¹ * u⁻¹ := by group
  have hSq : (u * q * u⁻¹) ^ 2 = u * q ^ 2 * u⁻¹ := by
    simp only [pow_two]
    group
  simp only [petiteQuarterDifferentialOperator]
  rw [hInv, ← Units.val_pow_eq_pow_val, hSq]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_sub, sub_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- When the fourth power acts by minus one, reversing the rotation negates
the prescribed infinitesimal operator.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem petiteQuarterDifferentialOperator_inv (q : Rˣ) (hq : (q : R) ^ 4 = -1) :
    petiteQuarterDifferentialOperator q⁻¹ = -petiteQuarterDifferentialOperator q := by
  have hpow : (q⁻¹) ^ 2 * q ^ 4 = q ^ 2 := by group
  have hSq : (↑q⁻¹ : R) ^ 2 = -(q : R) ^ 2 := by
    have h := congrArg (fun u : Rˣ ↦ (u : R)) hpow
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hq, mul_neg, mul_one] at h
    exact neg_injective (by simpa only [neg_neg] using h)
  have hdiff : (↑q⁻¹ : R) - (q : R) = -((q : R) - (↑q⁻¹ : R)) := by abel
  simp only [petiteQuarterDifferentialOperator, inv_inv, hSq, hdiff, smul_neg]
  abel

end Langlands.RealCoveringGroups
