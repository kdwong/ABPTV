import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.PolynomialTranslation

/-! # Polynomial moments of a grading operator -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A matrix coefficient evaluated on polynomials in the grading operator.

Blueprint: harish_chandra.grading_moment
-/
def moment (A : End ℂ V) : Dual ℂ V →ₗ[ℂ] V →ₗ[ℂ] Dual ℂ ℂ[X] :=
  LinearMap.mk₂ ℂ (fun f v ↦ f.comp ((LinearMap.applyₗ v).comp (aeval A).toLinearMap))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

/-- The value on the constant polynomial.

Blueprint: harish_chandra.grading_moment
-/
theorem moment_one (A : End ℂ V) (f : Dual ℂ V) (v : V) :
    moment A f v 1 = f v := by
  change f (aeval A (1 : ℂ[X]) v) = _
  rw [map_one,End.one_apply]

/-- Iterating translation amounts to shifting the grading operator.

Blueprint: harish_chandra.grading_moment
-/
theorem translate_moment (A : End ℂ V) (f : Dual ℂ V) (v : V) (n : ℕ) (p : ℂ[X]) :
    (translate ^ n) (moment A f v) p = f (aeval (A+n) p v) := by
  induction n generalizing p with
  | zero => rw [pow_zero,End.one_apply,Nat.cast_zero,add_zero]; rfl
  | succ n ih =>
    rw [pow_succ',End.mul_apply,translate_apply,ih,← aeval_algHom_apply,map_add,aeval_X,
      map_one,Nat.cast_succ,add_assoc]

/-- Polynomial evaluation preserves an intertwining relation.

Blueprint: harish_chandra.grading_moment
-/
theorem aeval_intertwine {A B U : End ℂ V} (h : A * U = U * B) (p : ℂ[X]) :
    aeval A p * U = U * aeval B p := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,aeval_C,Algebra.commutes]
  | add p q hp hq => rw [map_add,map_add,add_mul,mul_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval A) _ X,map_mul (aeval B) _ X,aeval_X,aeval_X,mul_assoc,h,
      ← mul_assoc,ih,mul_assoc]

/-- A positive weight translates the coefficient on the test vector.

Blueprint: harish_chandra.grading_moment
-/
theorem moment_positive {A B : End ℂ V} {n : ℕ} (h : A * B = B * (A + n))
    (f : Dual ℂ V) (v : V) : moment A f (B v) = (translate ^ n) (moment A (f.comp B) v) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [translate_moment]
  exact congrArg f (LinearMap.congr_fun (aeval_intertwine h p) v)

/-- A negative weight translates the coefficient on the argument.

Blueprint: harish_chandra.grading_moment
-/
theorem moment_negative {A C : End ℂ V} {n : ℕ} (h : (A + n) * C = C * A)
    (f : Dual ℂ V) (v : V) : moment A (f.comp C) v = (translate ^ n) (moment A f (C v)) := by
  refine LinearMap.ext fun p ↦ ?_
  rw [translate_moment]
  exact congrArg f (LinearMap.congr_fun (aeval_intertwine h p).symm v)

end Langlands.HarishChandra.Osborne
