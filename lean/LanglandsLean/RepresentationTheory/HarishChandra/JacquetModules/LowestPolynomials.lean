import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds

/-! # Annihilating the positive layers above a lowest exponent -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {S : Finset ℝ}
  (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
  (hS : ∀ c ∈ S, 0 < c)
  (p : Polynomial ℂ) (hp : ∀ s : ℝ, 0 < s → p.eval (χ - s) ≠ 0)
  (ha : ∀ v, aeval A p v ∈ power N 1)

include hN hS p hp ha

set_option maxHeartbeats 500000 in
/-- The ordinary exponent may have Jordan blocks. Its strict lower
ray still avoids the grading on all positive layers, including at
the exponent itself.

Blueprint: harish_chandra.lowest_polynomials
-/
theorem lowest_polynomials (n : ℕ) :
    ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
      ∀ v ∈ power N 1, aeval A b v ∈ power N n := by
  induction n with
  | zero => exact ⟨1, fun t _ ↦ by rw [eval_one]; exact one_ne_zero, fun _ _ ↦ Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨a, h₁, h₂⟩ := ih
    let b := a * p
    have hb (v : V) : aeval A b v ∈ power N n := by
      rw [show b = a * p from rfl,map_mul,End.mul_apply]
      exact h₂ _ (ha v)
    let R := ∏ c ∈ S, b.comp (X - C (c : ℂ))
    refine ⟨R,fun t ht ↦ ?_,?_⟩
    · unfold R
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c hc ↦ ?_
      have hc' := add_pos_of_nonneg_of_pos ht (hS c hc)
      rw [eval_comp,eval_sub,eval_X,eval_C,show χ - t - c = χ - ↑(t+c) by
        rw [Complex.ofReal_add]; abel]
      unfold b
      rw [eval_mul]
      exact mul_ne_zero (h₁ _ hc'.le) (hp _ hc')
    change power N 1 ≤ (power N (n+1)).comap (aeval A R)
    refine power_le fun Y hy v _ ↦ ?_
    obtain ⟨c, hc, h⟩ := hN Y hy
    have hd : b.comp (X - C (c : ℂ)) ∣ R :=
      Finset.dvd_prod_of_mem (fun t : ℝ ↦ b.comp (X - C (t : ℂ))) hc
    obtain ⟨u, hu⟩ := hd
    change aeval A R (Y v) ∈ power N (n+1)
    rw [hu,mul_comm,map_mul,End.mul_apply,polynomial_shift h]
    exact polynomial_mem (A := A) (S := power N (n+1))
      (fun _ h ↦ grading_stable hN _ h) u _ (apply_mem hy (hb v))

/-- The normalization used to lift ordinary eigenvectors.

Blueprint: harish_chandra.lowest_polynomials
-/
theorem lowest_normalized :
    ∃ b : ℕ → Polynomial ℂ, (∀ n, (b n).eval χ = 1) ∧
      ∀ n v, v ∈ power N 1 → aeval A (b n) v ∈ power N n := by
  choose a hn h using lowest_polynomials hN hS p hp ha
  have hn' (n) : (a n).eval χ ≠ 0 := by
    simpa only [Complex.ofReal_zero, sub_zero] using hn n 0 le_rfl
  refine ⟨fun n ↦ C (((a n).eval χ)⁻¹) * a n, fun n ↦ ?_, fun n v hv ↦ ?_⟩
  · rw [eval_mul, eval_C, inv_mul_cancel₀ (hn' n)]
  · rw [map_mul, aeval_C, End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, End.one_apply]
    exact Submodule.smul_mem _ _ (h n v hv)

end Langlands.HarishChandra.Jacquet
