import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Polynomials in the grading operator -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {A : End ℂ V}

private theorem scalar_apply (a : ℂ) (x : V) :
    algebraMap ℂ (End ℂ V) a x = a • x := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply]

/-- Invariance under all polynomials in the grading operator.

Blueprint: harish_chandra.jacquet_polynomial
-/
theorem polynomial_mem {S : Submodule ℂ V} (hs : ∀ v ∈ S, A v ∈ S) (p : Polynomial ℂ)
    (v : V) (hv : v ∈ S) : aeval A p v ∈ S := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => rw [aeval_C, scalar_apply]; exact S.smul_mem _ hv
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (hp _ hv) (hq _ hv)
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, End.mul_apply]
    exact ih _ (hs _ hv)

/-- An intertwining relation on the generator extends to every polynomial.

Blueprint: harish_chandra.jacquet_polynomial
-/
theorem polynomial_intertwine {B : End ℂ W} {T : V →ₗ[ℂ] W}
    (ht : ∀ v, T (A v) = B (T v)) (p : Polynomial ℂ) (v : V) :
    T (aeval A p v) = aeval B p (T v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => rw [aeval_C, aeval_C, scalar_apply, scalar_apply, map_smul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval A), map_mul (aeval B), aeval_X, aeval_X, End.mul_apply,
      End.mul_apply, ih, ht]

/-- A functional or quotient on which the grading is scalar.

Blueprint: harish_chandra.jacquet_polynomial
-/
theorem polynomial_weight {q : V →ₗ[ℂ] W} {χ : ℂ} (hq : ∀ v, q (A v) = χ • q v)
    (p : Polynomial ℂ) (v : V) : q (aeval A p v) = p.eval χ • q v := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => rw [aeval_C, scalar_apply, map_smul, eval_C]
  | add p r hp hr =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hr, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, End.mul_apply, ih,
      hq, smul_smul, eval_mul (q := X), eval_X]

/-- Move a shifted polynomial through a root operator.

Blueprint: harish_chandra.jacquet_polynomial
-/
theorem polynomial_shift {Y : End ℂ V} {c : ℂ}
    (hy : ∀ v, A (Y v) - Y (A v) = c • Y v) (p : Polynomial ℂ) (v : V) :
    aeval A (p.comp (X - C c)) (Y v) = Y (aeval A p v) := by
  rw [aeval_comp, map_sub, aeval_X, aeval_C]
  exact (polynomial_intertwine (T := Y) (A := A) (B := A - algebraMap ℂ (End ℂ V) c)
    (fun v ↦ by rw [LinearMap.sub_apply, scalar_apply, ← hy, sub_sub_cancel]) p v).symm

/-- On a vector of weight χ modulo a stable subspace, a polynomial
acts as its value at χ modulo that subspace.

Blueprint: harish_chandra.jacquet_polynomial
-/
theorem polynomial_residue {S : Submodule ℂ V} (hs : ∀ v ∈ S, A v ∈ S)
    {χ : ℂ} {v : V} (hv : A v - χ • v ∈ S) (p : Polynomial ℂ) :
    aeval A p v - p.eval χ • v ∈ S := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := χ) (p := p)
  have he := congrArg (fun b : Polynomial ℂ ↦ aeval A b v) hq
  rw [mul_comm] at he
  simp only [map_mul, map_sub, aeval_X, aeval_C, End.mul_apply, LinearMap.sub_apply,
    scalar_apply] at he
  rw [he, ← map_sub]
  exact polynomial_mem hs q _ hv

end Langlands.HarishChandra.Jacquet
