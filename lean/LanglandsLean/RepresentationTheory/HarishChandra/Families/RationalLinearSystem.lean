import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Rational dependence of finite dimensional solutions -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω ι : Type*} (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (z₀ : Ω)
  {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]

set_option maxHeartbeats 750000 in
/-- Elimination with pivots nonzero at a specified point. Neither
the set of equations nor the parameter set need be finite.

Blueprint: harish_chandra.rational_linear_system
-/
theorem rational_linear_system (l : ι → Ω → Dual ℂ E) (hl : ∀ i x, (fun z ↦ l i z x) ∈ R)
    (h₀ : ∀ x, (∀ i, l i z₀ x = 0) → x = 0)
    (b : ι → Ω → ℂ) (hb : ∀ i, b i ∈ R) (c : Ω → ℂ)
    (x : Ω → E) (hx : ∀ z ∈ S, ∀ i, l i z (x z) = b i z * c z)
    (h : Ω → Dual ℂ E) (hh : ∀ y, (fun z ↦ h z y) ∈ R) :
    ∃ p ∈ R, ∃ q ∈ R, p z₀ ≠ 0 ∧ ∀ z ∈ S, p z * h z (x z) = q z * c z := by
  induction hn : finrank ℂ E using Nat.strong_induction_on generalizing E b with
  | h n ih =>
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨1, R.one_mem, 0, R.zero_mem, one_ne_zero, fun z _ ↦ by
        rw [Subsingleton.elim (x z) 0, map_zero, mul_zero, Pi.zero_apply, zero_mul]⟩
    obtain ⟨a, ha⟩ := exists_ne (0 : E)
    obtain ⟨j, hj⟩ : ∃ j, l j z₀ a ≠ 0 := not_forall.mp (fun e ↦ ha (h₀ a e))
    let U := LinearMap.ker (l j z₀)
    have hU : finrank ℂ U < n := by
      rw [← hn]
      have hlt : U < ⊤ := lt_top_iff_ne_top.mpr fun e ↦ hj
        (show a ∈ U from e.symm ▸ Submodule.mem_top)
      simpa using Submodule.finrank_lt_finrank_of_lt hlt
    let d := fun z ↦ l j z a
    let r := fun z ↦ l j z₀ (x z) / d z₀
    let y : Ω → U := fun z ↦ ⟨x z - r z • a, by
      change l j z₀ (x z - r z • a) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]⟩
    let reduce := fun (f : Ω → Dual ℂ E) z ↦
      ((d z) • f z - f z a • l j z).comp U.subtype
    have he (f : Ω → Dual ℂ E) (z : Ω) (u : U) :
        reduce f z u = d z * f z u.val - f z a * l j z u.val := rfl
    have hr (f : Ω → Dual ℂ E) (hf : ∀ v, (fun z ↦ f z v) ∈ R) (u : U) :
        (fun z ↦ reduce f z u) ∈ R :=
      R.sub_mem (R.mul_mem (hl j a) (hf u.val)) (R.mul_mem (hf a) (hl j u.val))
    have hsep (u : U) (hu : ∀ i, reduce (l i) z₀ u = 0) : u = 0 := by
      refine Subtype.ext (h₀ u.val fun i ↦ ?_)
      have hi := hu i
      rw [he, show l j z₀ u.val = 0 from u.property, mul_zero, sub_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hj
    have hv (f : Ω → Dual ℂ E) (z : Ω) :
        reduce f z (y z) = d z * f z (x z) - f z a * l j z (x z) := by
      simp only [he, y, d, map_sub, map_smul, smul_eq_mul]
      ring
    let b' := fun i z ↦ d z * b i z - l i z a * b j z
    have hb' (i) : b' i ∈ R :=
      R.sub_mem (R.mul_mem (hl j a) (hb i)) (R.mul_mem (hl i a) (hb j))
    have hy (z) (hz : z ∈ S) (i) : reduce (l i) z (y z) = b' i z * c z := by
      rw [hv, hx z hz, hx z hz]
      unfold b'
      ring
    obtain ⟨p, hp, q, hq, hp₀, heq⟩ := ih _ hU (fun i ↦ reduce (l i))
      (fun i ↦ hr _ (hl i)) hsep b' hb' y hy (reduce h) (hr h hh) rfl
    refine ⟨p * d, R.mul_mem hp (hl j a), q + p * (fun z ↦ h z a) * b j,
      R.add_mem hq (R.mul_mem (R.mul_mem hp (hh a)) (hb j)), mul_ne_zero hp₀ hj, ?_⟩
    intro z hz
    have eq := heq z hz
    rw [hv, hx z hz] at eq
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [add_mul, ← eq]
    ring

end Langlands.HarishChandra
