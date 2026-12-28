import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetSpectrum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Polynomial annihilators of restricted functionals -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {U : Submodule ℂ V} {χ : ℂ}
  (hU : ∀ v ∈ U, A v ∈ U)

/-- Locally algebraic functionals on U for the transpose, with
annihilators nonzero on the lower ray from χ.

Blueprint: harish_chandra.jacquet_tests
-/
def testSpace (χ : ℂ) (hU : ∀ v ∈ U, A v ∈ U) : Submodule ℂ (Dual ℂ V) where
  carrier := {f | ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
      ∀ v ∈ U, f (aeval A b v) = 0}
  zero_mem' := ⟨1, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨b,hb,hf⟩ ⟨c,hc,hg⟩
    refine ⟨b*c, fun t ht ↦ ?_, fun v hv ↦ ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero (hb t ht) (hc t ht)
    · have hf' : f (aeval A (b*c) v) = 0 := by
        rw [map_mul, End.mul_apply]
        exact hf _ (polynomial_mem hU c v hv)
      rw [LinearMap.add_apply, hf', zero_add, mul_comm b, map_mul, End.mul_apply]
      exact hg _ (polynomial_mem hU b v hv)
  smul_mem' := by
    rintro c f ⟨b,hb,hf⟩
    exact ⟨b, hb, fun v hv ↦ by rw [LinearMap.smul_apply, hf _ hv, smul_zero]⟩

/-- The annihilator of the evaluation kernel belongs to the test space.

Blueprint: harish_chandra.jacquet_tests
-/
theorem testSpace_ker {f : Dual ℂ V} (hf : ∀ v ∈ U, f v = 0) : f ∈ testSpace χ hU :=
  ⟨1, fun _ _ ↦ by simp, fun v hv ↦ by rw [map_one, End.one_apply]; exact hf _ hv⟩

private theorem testSpace_step {μ : ℂ} (hm : μ.re < -χ.re)
    {f : Dual ℂ V} (hf : (-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) f ∈ testSpace χ hU) :
    f ∈ testSpace χ hU := by
  obtain ⟨b,hb,hf⟩ := hf
  refine ⟨(X + C μ) * b, fun t ht ↦ ?_, fun v hv ↦ ?_⟩
  · rw [eval_mul, eval_add, eval_X, eval_C]
    refine mul_ne_zero (fun he ↦ ?_) (hb t ht)
    have hr := congrArg Complex.re he
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  · have h := hf _ hv
    change -f (A (aeval A b v)) - μ * f (aeval A b v) = 0 at h
    rw [sub_eq_zero, neg_eq_iff_eq_neg] at h
    rw [map_mul, End.mul_apply, map_add, aeval_X, aeval_C, LinearMap.add_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply,
      map_add, map_smul, smul_eq_mul, h, neg_add_cancel]

/-- The contragredient grading is the negative transpose. A generalized
weight below the threshold contributes a power of a linear factor.

Blueprint: harish_chandra.jacquet_tests
-/
theorem testSpace_generalized {μ : ℂ} (hm : μ.re < -χ.re) {m : ℕ} {f : Dual ℂ V}
    (hf : ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ testSpace χ hU) :
    f ∈ testSpace χ hU := by
  induction m generalizing f with
  | zero => simpa only [pow_zero, End.one_apply] using hf
  | succ m ih =>
    rw [pow_succ, End.mul_apply] at hf
    exact testSpace_step hU hm (ih hf)

/-- It is enough to check generalized weights on each piece of a filtration.

Blueprint: harish_chandra.jacquet_tests
-/
theorem testSpace_filtration (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ)
    (h0 : ∀ f ∈ F 0, ∀ v ∈ U, f v = 0)
    (hstep : ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < -χ.re ∧
      ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}) :
    F s ≤ testSpace χ hU := by
  induction s with
  | zero => exact fun _ hf ↦ testSpace_ker hU (h0 _ hf)
  | succ s ih =>
    have hl := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    refine (hstep s (Nat.lt_succ_self _)).trans (Submodule.span_le.mpr ?_)
    rintro f ⟨μ,hm,m,hf⟩
    exact testSpace_generalized hU hm (hl hf)

end Langlands.HarishChandra.Jacquet
