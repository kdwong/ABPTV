import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Traces with coefficients in an associative complex algebra -/

noncomputable section

namespace Langlands.HarishChandra.Osborne

variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℂ R]

/-- Only the entries of the scalar matrix have to commute with
the entries of the other factor.

Blueprint: harish_chandra.scalar_conjugation
-/
theorem trace_scalar_cycle (U : Matrix ι ι ℂ) (D : Matrix ι ι R) :
    (U.map (algebraMap ℂ R) * D).trace = (D * U.map (algebraMap ℂ R)).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Algebra.commutes _ _

/-- Scalar change of basis leaves traces of all powers invariant.

Blueprint: harish_chandra.scalar_conjugation
-/
theorem trace_scalar_conjugation [DecidableEq ι] (U V : Matrix ι ι ℂ)
    (hu : U * V = 1) (hv : V * U = 1) (D : Matrix ι ι R) (φ : R →+* R)
    (he : D.map φ = U.map (algebraMap ℂ R) * D * V.map (algebraMap ℂ R)) (n : ℕ) :
    φ (D^n).trace = (D^n).trace := by
  let a := (algebraMap ℂ R).mapMatrix (m := ι)
  have hu' : a U * a V = 1 := by rw [← map_mul,hu,map_one]
  have hv' : a V * a U = 1 := by rw [← map_mul,hv,map_one]
  change D.map φ = a U * D * a V at he
  have hp (d : ℕ) : (D.map φ)^d = a U * D^d * a V := by
    induction d with
    | zero => rw [pow_zero,pow_zero,mul_one,hu']
    | succ d ih =>
      rw [pow_succ,ih,he,pow_succ,← mul_assoc,← mul_assoc,← mul_assoc,
        mul_assoc _ (a V) (a U),hv',mul_one,mul_assoc (a U)]
  rw [AddMonoidHom.map_trace,Matrix.map_pow,hp,mul_assoc]
  exact (trace_scalar_cycle U (D^n * a V)).trans
    (show (D^n * a V * a U).trace = _ by rw [mul_assoc,hv',mul_one])

end Langlands.HarishChandra.Osborne
