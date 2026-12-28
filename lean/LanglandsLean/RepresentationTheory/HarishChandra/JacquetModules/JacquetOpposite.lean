import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetAction
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetProjection

/-! # The lowest weight and the opposite nilradical -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}
  (ha : ∀ n, power N n ≤ (power N n).comap A)

variable (hq : ∀ v, q (A v) = χ • q v) (p : ℕ → Polynomial ℂ)
  (hk : ∀ n v, q v = 0 → aeval A (p n) v ∈ power N n)
  (hne : ∀ n (t : ℝ), 0 ≤ t → (p n).eval (χ - t) ≠ 0)

include ha hq hk hne

/-- Every lower weight obtained by subtracting a positive real number
is absent at each finite level.

Blueprint: harish_chandra.jacquet_opposite
-/
theorem lower_weight_zero {n : ℕ} {v : V} {c : ℝ} (hc : 0 < c)
    (hv : A v - (χ - c) • v ∈ power N n) : v ∈ power N n := by
  let b := p n * (X - C χ)
  have h₁ : aeval A b v ∈ power N n := by
    unfold b
    rw [map_mul, End.mul_apply]
    apply hk
    rw [polynomial_weight hq, eval_sub, eval_X, eval_C, sub_self, zero_smul]
  have hb : b.eval (χ - c) ≠ 0 := by
    unfold b
    rw [eval_mul, eval_sub, eval_X, eval_C, sub_right_comm, sub_self, zero_sub]
    exact mul_ne_zero (hne n _ hc.le) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc.ne'))
  have h₂ := polynomial_residue (A := A) (S := power N n) (fun _ h ↦ ha n h) hv b
  have hs := ((power N n).sub_mem_iff_right h₁).mp h₂
  simpa only [inv_smul_smul₀ hb] using (power N n).smul_mem (b.eval (χ-c))⁻¹ hs

/-- A negative weight operator of finite filtration degree kills
the extremal weight space of the completion.

Blueprint: harish_chandra.jacquet_opposite
-/
theorem opposite_zero {T : End ℂ V} {c : ℝ} (hc : 0 < c)
    (ht : ∀ v, A (T v) - T (A v) = -(c : ℂ) • T v)
    (hd : ∃ d : ℕ, ∀ n, power N (n+d) ≤ (power N n).comap T)
    {z : completion N} (hz : z ∈ weightSpace ha χ) : Acts T z 0 := by
  obtain ⟨d,hd⟩ := hd
  refine fun n ↦ ⟨n+d, fun v hv ↦ ?_⟩
  rw [map_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply lower_weight_zero ha hq p hk hne hc
  have hx : T (A v - χ • v) ∈ power N n := hd n ((mem_weightSpace ha z).mp hz _ _ hv)
  rw [map_sub, map_smul] at hx
  rw [sub_smul, sub_eq_iff_eq_add.mp (ht v), neg_smul]
  convert hx using 1
  abel

end Langlands.HarishChandra.Jacquet
