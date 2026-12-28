import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Abel

/-! # Propagating an extremal exponent to higher coinvariants -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}
  {S : Finset ℝ}
  (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)

include hN

/-- The grading operator descends to every truncated Jacquet quotient.

Blueprint: harish_chandra.jacquet_bounds
-/
theorem grading_stable (n : ℕ) : power N n ≤ (power N n).comap A := by
  refine stable _ (fun Y hY ↦ ?_) _
  obtain ⟨c,_,hc⟩ := hN Y hY
  rw [show A * Y - Y * A = (c : ℂ) • Y from LinearMap.ext hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hY)

set_option maxHeartbeats 580000 in
/-- An exponent estimate on ordinary coinvariants gives corresponding
polynomial annihilators at every degree of the filtration.

Blueprint: harish_chandra.jacquet_bounds
-/
theorem extremal_polynomials (hS : ∀ c ∈ S, 0 < c)
    (hq : ∀ v, q (A v) = χ • q v)
    (p : Polynomial ℂ) (hp : ∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0)
    (hk : ∀ v, q v = 0 → aeval A p v ∈ power N 1) (n : ℕ) :
    ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
      ∀ v, q v = 0 → aeval A b v ∈ power N n := by
  induction n with
  | zero => exact ⟨1, fun t _ ↦ by rw [eval_one]; exact one_ne_zero, fun _ _ ↦ Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨a, ha, he⟩ := ih
    let b := a * (X - C χ)
    have hb (v : V) : aeval A b v ∈ power N n := by
      unfold b
      rw [map_mul, End.mul_apply]
      apply he
      rw [polynomial_weight hq, eval_sub, eval_X, eval_C, sub_self, zero_smul]
    let R := ∏ c ∈ S, b.comp (X - C (c : ℂ))
    have hR : power N 1 ≤ (power N (n+1)).comap (aeval A R) := by
      refine power_le fun Y hy v _ ↦ ?_
      obtain ⟨c, hc, h⟩ := hN Y hy
      have hd : b.comp (X - C (c : ℂ)) ∣ R :=
        Finset.dvd_prod_of_mem (fun t : ℝ ↦ b.comp (X - C (t : ℂ))) hc
      obtain ⟨u, hu⟩ := hd
      change aeval A R (Y v) ∈ power N (n+1)
      rw [hu, mul_comm, map_mul, End.mul_apply, polynomial_shift h]
      exact polynomial_mem (A := A) (S := power N (n+1))
        (fun _ h ↦ grading_stable hN _ h) u _ (apply_mem hy (hb v))
    refine ⟨R * p, fun t ht ↦ ?_, fun v hv ↦ ?_⟩
    · rw [eval_mul]
      refine mul_ne_zero ?_ (hp _ ht)
      unfold R
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
      have hc' := add_pos_of_nonneg_of_pos ht (hS c hc)
      rw [eval_comp, eval_sub, eval_X, eval_C, show χ - t - c = χ - ↑(t+c) by
        rw [Complex.ofReal_add]; abel]
      unfold b
      rw [eval_mul, eval_sub, eval_X, eval_C, sub_right_comm, sub_self, zero_sub]
      exact mul_ne_zero (ha _ hc'.le) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc'.ne'))
    · rw [map_mul, End.mul_apply]
      exact hR (hk v hv)

end Langlands.HarishChandra.Jacquet
