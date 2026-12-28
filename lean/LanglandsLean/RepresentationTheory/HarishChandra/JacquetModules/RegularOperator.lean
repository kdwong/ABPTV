import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # First-order operators with regular coefficients -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

/-- The first-order operator given by multiplication plus a derivation.

Blueprint: harish_chandra.regular_operator
-/
def regularOperator (b : R) (D : Derivation ℂ R R) : End ℂ R :=
  LinearMap.mulLeft ℂ b + D.toLinearMap

/-- A finite sum of derivations with regular coefficients.

Blueprint: harish_chandra.regular_operator
-/
def regularField (D : J → Derivation ℂ R R) (c : J → R) : Derivation ℂ R R :=
  ∑ j, c j • D j

/-- Evaluation of the vector field.

Blueprint: harish_chandra.regular_weight
-/
theorem regularField_apply (D : J → Derivation ℂ R R) (c : J → R) (f : R) :
    regularField D c f = ∑ j, c j * D j f := by
  let e : Derivation ℂ R R →+ R := ⟨⟨fun A ↦ A f,rfl⟩,fun _ _ ↦ rfl⟩
  exact map_sum e (fun j ↦ c j • D j) Finset.univ

/-- Leibniz identity for an operator of order at most one.

Blueprint: harish_chandra.regular_weight
-/
theorem regularOperator_leibniz (b : R) (D : Derivation ℂ R R) (x y : R) :
    regularOperator b D (x*y) =
      (regularOperator b D x - x * regularOperator b D 1)*y + x*regularOperator b D y := by
  change b * (x*y) + D (x*y) = (b*x + D x - x*(b*1 + D 1))*y + x*(b*y+D y)
  rw [D.leibniz,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul]
  ring

/-- Multiplication by a power of a relative invariant changes the scalar term.

Blueprint: harish_chandra.regular_weight
-/
theorem regular_weight {D : Derivation ℂ R R} {d t : R} (hd : D d = t * d)
    (n : ℕ) (b f : R) :
    d^n * regularOperator b D f = regularOperator (b - (n : R)*t) D (d^n * f) := by
  have h (n : ℕ) : D (d^n) = (n : R) * t * d^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,D.leibniz,hd,ih,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
      ring
  change d^n * (b*f + D f) = (b - (n : R)*t) * (d^n * f) + D (d^n * f)
  rw [D.leibniz,h,smul_eq_mul,smul_eq_mul]
  ring

end Langlands.HarishChandra.Jacquet
