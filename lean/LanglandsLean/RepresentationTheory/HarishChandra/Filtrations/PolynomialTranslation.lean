import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Translation on the algebraic dual of the polynomial ring -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

/-- The transpose of substitution of X + 1 for X.

Blueprint: harish_chandra.polynomial_translation
-/
def translate : End ℂ (Dual ℂ ℂ[X]) :=
  (aeval (X + 1 : ℂ[X])).toLinearMap.dualMap

/-- The value of the translation on a polynomial.

Blueprint: harish_chandra.polynomial_translation
-/
theorem translate_apply (f : Dual ℂ ℂ[X]) (p : ℂ[X]) :
    translate f p = f (aeval (X + 1) p) := rfl

/-- In characteristic zero the transpose of polynomial translation
has no eigenvectors.

Blueprint: harish_chandra.polynomial_translation
-/
theorem translate_no_eigenvector {f : Dual ℂ ℂ[X]} {c : ℂ}
    (he : translate f = c • f) : f = 0 := by
  have h (n : ℕ) :
      (∑ j ∈ Finset.range n, (n.choose j : ℂ) * f (X ^ j)) + f (X ^ n) = c * f (X ^ n) := by
    have hh := LinearMap.congr_fun he (X ^ n)
    rw [translate_apply,map_pow,aeval_X,add_pow,map_sum,Finset.sum_range_succ] at hh
    have hmul (p : ℂ[X]) (j : ℕ) : f (p * (j : ℂ[X])) = j * f p := by
      rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
    simpa only [one_pow,mul_one,hmul,Nat.choose_self,Nat.cast_one,one_mul,
      LinearMap.smul_apply,smul_eq_mul] using hh
  have hz (n : ℕ) : f (X ^ n) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra hn
      have ha := h n
      rw [Finset.sum_eq_zero (fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj),mul_zero]),
        zero_add] at ha
      have hc : c = 1 := (mul_right_cancel₀ hn (ha.symm.trans (one_mul _).symm))
      have hb := h (n+1)
      rw [hc,one_mul,Finset.sum_range_succ,Finset.sum_eq_zero
        (fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj),mul_zero]),zero_add,
        Nat.choose_succ_self_right,add_eq_right] at hb
      exact (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hn) hb
  refine LinearMap.ext fun p ↦ ?_
  change f p = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,zero_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,hz,smul_zero]

end Langlands.HarishChandra.Osborne
