import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ProductAction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.Contragredient
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Matrix powers, intertwining maps and negative transpose -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W ι : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {τ : g →ₗ⁅ℂ⁆ End ℂ W}
  [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g) (T : V →ₗ[ℂ] W)
  (h : ∀ X v, T (σ X v) = τ X (T v))

include h in
/-- Each entry of a matrix power is natural in the Lie module.

Blueprint: harish_chandra.trace_naturality
-/
theorem power_natural (n : ℕ) (j k : ι) (v : V) :
    T ((A.map σ ^ n) j k v) = (A.map τ ^ n) j k (T v) := by
  induction n generalizing j with
  | zero =>
    by_cases hj : j = k <;> simp [hj]
  | succ n ih =>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply,Matrix.map_apply,LinearMap.sum_apply,End.mul_apply,map_sum,h,ih]

include h in
/-- The same assertion holds for the trace of each power.

Blueprint: harish_chandra.trace_naturality
-/
theorem trace_natural (n : ℕ) (v : V) :
    T ((A.map σ ^ n).trace v) = (A.map τ ^ n).trace (T v) := by
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.sum_apply,map_sum,power_natural A T h]

/-- On the algebraic dual one must transpose the matrix and reverse its sign.

Blueprint: harish_chandra.trace_naturality
-/
theorem power_transpose (σ : g →ₗ⁅ℂ⁆ End ℂ V) (n : ℕ) (j k : ι)
    (f : Dual ℂ V) (v : V) :
    ((-A.transpose).map (negativeTranspose σ) ^ n) j k f v = f ((A.map σ ^ n) k j v) := by
  induction n generalizing j v with
  | zero =>
    by_cases hj : j = k
    · subst k
      simp
    simp [hj,Ne.symm hj]
  | succ n ih =>
    rw [pow_succ',pow_succ (A.map σ)]
    simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.neg_apply,Matrix.transpose_apply,
      LinearMap.sum_apply,End.mul_apply,map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let u := ((-A.transpose).map (negativeTranspose σ) ^ n) l k f
    change -u (σ (-A l j) v) = _
    rw [map_neg,LinearMap.neg_apply,map_neg,neg_neg]
    exact ih l (σ (A l j) v)

/-- On the algebraic dual the trace is the transpose of the original trace.

Blueprint: harish_chandra.trace_naturality
-/
theorem trace_transpose (σ : g →ₗ⁅ℂ⁆ End ℂ V) (n : ℕ) (f : Dual ℂ V) (v : V) :
    ((-A.transpose).map (negativeTranspose σ) ^ n).trace f v = f ((A.map σ ^ n).trace v) := by
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.sum_apply,map_sum,power_transpose]

end Langlands.HarishChandra.Osborne
