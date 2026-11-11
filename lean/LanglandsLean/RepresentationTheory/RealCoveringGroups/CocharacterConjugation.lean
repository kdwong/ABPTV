import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Conjugation by an integral diagonal cocharacter

The home entry is `unitary_shimura.cocharacter_conjugation`.
The weight filtration is described by Mathlib's block triangular matrices,
using the reverse of the order on the cocharacter weights.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Matrix Polynomial
open scoped BigOperators

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [CommRing B]

/-- Conjugation by the diagonal cocharacter extends to the polynomial ring
on matrices that preserve its weight filtration.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterConjugationPolynomial (m : ι → ℤ) :
    blockTriangularSubsemiring B (fun i ↦ -m i) →+* Matrix ι ι (Polynomial B) where
  toFun A i j := C (A.val i j) * X ^ (m i - m j).toNat
  map_zero' := by
    ext i j
    simp
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne h]
  map_add' A D := by
    apply Matrix.ext
    intro i j
    change C (A.val i j + D.val i j) * X ^ (m i - m j).toNat = _
    rw [map_add, add_mul]
    rfl
  map_mul' A D := by
    apply Matrix.ext
    intro i j
    change C (∑ k, A.val i k * D.val k j) * X ^ (m i - m j).toNat =
      ∑ k, (C (A.val i k) * X ^ (m i - m k).toNat) *
        (C (D.val k j) * X ^ (m k - m j).toNat)
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : m k ≤ m i
    · by_cases hkj : m j ≤ m k
      · have hsum : (m i - m j).toNat = (m i - m k).toNat + (m k - m j).toNat := by
          omega
        rw [hsum, pow_add, map_mul]
        ring
      · have hz : D.val k j = 0 := D.property (by
          change -m j < -m k
          omega)
        simp [hz]
    · have hz : A.val i k = 0 := A.property (by
        change -m k < -m i
        omega)
      simp [hz]

/-- The invertible matrices preserving the cocharacter weight filtration.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterMatrixStabilizer (m : ι → ℤ) : Subgroup (GL ι B) where
  carrier := {g | (g : Matrix ι ι B).BlockTriangular (fun i ↦ -m i)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' h₁ h₂ := Matrix.BlockTriangular.mul h₁ h₂
  inv_mem' {g} h := by
    let : Invertible (g : Matrix ι ι B) := g.invertible
    change ((g⁻¹ : GL ι B) : Matrix ι ι B).BlockTriangular (fun i ↦ -m i)
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h

private def cocharacterMatrixStabilizerUnits (m : ι → ℤ) :
    cocharacterMatrixStabilizer (B := B) m →*
      (blockTriangularSubsemiring B (fun i ↦ -m i))ˣ where
  toFun g :=
    { val := ⟨g.val.val, g.property⟩
      inv := ⟨(g⁻¹).val.val, (g⁻¹).property⟩
      val_inv := Subtype.ext g.val.val_inv
      inv_val := Subtype.ext g.val.inv_val }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- The polynomial conjugation family is invertible, with inverse given by
applying the same family to the inverse matrix.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
def cocharacterConjugationFamily (m : ι → ℤ) :
    cocharacterMatrixStabilizer (B := B) m →* GL ι (Polynomial B) :=
  (Units.map (cocharacterConjugationPolynomial (B := B) m).toMonoidHom).comp
    (cocharacterMatrixStabilizerUnits m)

/-- Evaluation at a unit agrees with the original diagonal conjugation.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterConjugationFamily_eval_unit (m : ι → ℤ)
    (g : cocharacterMatrixStabilizer (B := B) m) (u : Bˣ) :
    (GeneralLinearGroup.map (Polynomial.evalRingHom (u : B))
      (cocharacterConjugationFamily m g) : Matrix ι ι B) =
      diagonal (fun i ↦ ((u ^ m i : Bˣ) : B)) * (g.val : Matrix ι ι B) *
        diagonal (fun j ↦ ((u ^ (-m j) : Bˣ) : B)) := by
  ext i j
  change Polynomial.eval (u : B) (C (g.val.val i j) * X ^ (m i - m j).toNat) = _
  simp only [eval_mul, eval_C, eval_pow, eval_X, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : m j ≤ m i
  · have hpow : u ^ (m i - m j).toNat = u ^ m i * u ^ (-m j) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hij), sub_eq_add_neg, zpow_add]
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_mul]
    ring
  · have hz : g.val.val i j = 0 := g.property (by
      change -m j < -m i
      omega)
    simp [hz]

/-- Evaluation at zero retains precisely the equal-weight blocks.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem cocharacterConjugationFamily_eval_zero (m : ι → ℤ)
    (g : cocharacterMatrixStabilizer (B := B) m) (i j : ι) :
    (GeneralLinearGroup.map (Polynomial.evalRingHom (0 : B))
      (cocharacterConjugationFamily m g) : Matrix ι ι B) i j =
      if m i = m j then g.val.val i j else 0 := by
  change Polynomial.eval 0 (C (g.val.val i j) * X ^ (m i - m j).toNat) = _
  rcases lt_trichotomy (m i) (m j) with h | h | h
  · have hz : g.val.val i j = 0 := g.property (by
      change -m j < -m i
      omega)
    simp [hz]
  · simp [h]
  · have hn : (m i - m j).toNat ≠ 0 := by omega
    simp [h.ne', hn]

end Langlands.RealCoveringGroups
