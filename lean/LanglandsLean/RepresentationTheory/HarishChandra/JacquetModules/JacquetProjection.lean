import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLifting
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds

/-! # Unique lifting of the extremal exponent -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {A : End ℂ V} {N : Set (End ℂ V)} {χ : ℂ} {q : V →ₗ[ℂ] W}
  (ha : ∀ n, power N n ≤ (power N n).comap A)

/-- Normalize all the annihilators by their nonzero values at χ.

Blueprint: harish_chandra.jacquet_projection
-/
theorem normalized_polynomials {S : Finset ℝ}
    (hN : ∀ Y ∈ N, ∃ c ∈ S, ∀ v, A (Y v) - Y (A v) = (c : ℂ) • Y v)
    (hS : ∀ c ∈ S, 0 < c) (hq : ∀ v, q (A v) = χ • q v)
    (p : Polynomial ℂ) (hp : ∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0)
    (hk : ∀ v, q v = 0 → aeval A p v ∈ power N 1) :
    ∃ b : ℕ → Polynomial ℂ, (∀ n, (b n).eval χ = 1) ∧
      (∀ n v, q v = 0 → aeval A (b n) v ∈ power N n) ∧
      ∀ n (t : ℝ), 0 ≤ t → (b n).eval (χ - t) ≠ 0 := by
  choose a hn h using extremal_polynomials hN hS hq p hp hk
  have hn' (n) : (a n).eval χ ≠ 0 := by
    simpa only [Complex.ofReal_zero, sub_zero] using hn n 0 le_rfl
  refine ⟨fun n ↦ C (((a n).eval χ)⁻¹) * a n, fun n ↦ ?_, fun n v hv ↦ ?_, fun n t ht ↦ ?_⟩
  · rw [eval_mul, eval_C, inv_mul_cancel₀ (hn' n)]
  · rw [map_mul, aeval_C, End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, End.one_apply]
    exact Submodule.smul_mem _ _ (h n v hv)
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero (hn' n)) (hn n t ht)

variable (hq : ∀ v, q (A v) = χ • q v) (p : ℕ → Polynomial ℂ)
  (hp : ∀ n, (p n).eval χ = 1)
  (hk : ∀ n v, q v = 0 → aeval A (p n) v ∈ power N n)

include hq hp hk

/-- Evaluation of the first component recovers the prescribed value.

Blueprint: harish_chandra.jacquet_projection
-/
theorem recover (h₁ : power N 1 ≤ LinearMap.ker q) (v w : V)
    (hw : (power N 1).mkQ w = component N 1 (project hq p hp hk v)) : q w = q v := by
  rw [project_component] at hw
  have he : q (w - aeval A (p 1) v) = 0 := h₁ ((Submodule.Quotient.eq _).mp hw)
  rwa [map_sub, polynomial_weight hq, hp, one_smul, sub_eq_zero] at he

/-- The first component determines every higher coefficient of
a vector of the specified weight.

Blueprint: harish_chandra.jacquet_projection
-/
theorem unique_weight {z : completion N} (hz : z ∈ weightSpace ha χ) {v : V}
    (hv : ∀ w, (power N 1).mkQ w = component N 1 z → q w = q v) :
    z = project hq p hp hk v := by
  refine ext fun n ↦ ?_
  obtain ⟨w, hw⟩ := (power N n).mkQ_surjective (component N n z)
  rw [← hw, project_component]
  apply (Submodule.Quotient.eq _).mpr
  by_cases h : 1 ≤ n
  · have hqv : q w = q v := hv w (by
      rw [← compatible z h, ← hw, Submodule.factor_mk])
    have h₁ := polynomial_residue (A := A) (S := power N n) (fun _ hv ↦ ha n hv)
      ((mem_weightSpace ha z).mp hz n w hw) (p n)
    rw [hp, one_smul] at h₁
    have h₂ := hk n (w-v) (by rw [map_sub, hqv, sub_self])
    rw [map_sub] at h₂
    simpa only [sub_sub_sub_cancel_left] using (power N n).sub_mem h₂ h₁
  · have hn : n = 0 := Nat.eq_zero_of_not_pos h
    rw [hn, power]
    exact Submodule.mem_top

/-- Each prescribed value in the image of q has a unique lift of weight χ.

Blueprint: harish_chandra.jacquet_projection
-/
theorem project_unique (h₁ : power N 1 ≤ LinearMap.ker q) (v : V) :
    ∃! z : completion N, z ∈ weightSpace ha χ ∧
      ∀ w, (power N 1).mkQ w = component N 1 z → q w = q v :=
  ⟨project hq p hp hk v, ⟨project_weight ha hq p hp hk v, recover hq p hp hk h₁ v⟩,
    fun _ h ↦ unique_weight ha hq p hp hk h.1 h.2⟩

end Langlands.HarishChandra.Jacquet
