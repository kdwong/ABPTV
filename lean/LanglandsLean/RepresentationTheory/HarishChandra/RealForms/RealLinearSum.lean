import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.BigOperators

/-! # Real part of a linear decomposition -/

noncomputable section

open scoped ComplexConjugate

namespace Langlands.HarishChandra

variable {V W J : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype J]

/-- The compact coefficients of a fixed vector can be taken real.

Blueprint: harish_chandra.real_linear_sum
-/
theorem real_linear_sum {S : W →ₗ⋆[ℂ] W} (hi : Function.Involutive S)
    (i : V →ₗ[ℂ] W) (h : ∀ v, ∃ w, S (i v) = i w)
    {Z : J → W} (hz : ∀ j, S (Z j) = Z j) {Y : W} (hy : S Y = Y)
    (v : V) (c : J → ℂ) (he : Y = i v + ∑ j, c j • Z j) :
    ∃ u, S (i u) = i u ∧ Y = i u + ∑ j, ((c j).re : ℂ) • Z j := by
  obtain ⟨w,hw⟩ := h v
  have he' := congrArg S he
  simp only [hy,map_add,hw,map_sum,map_smulₛₗ,hz] at he'
  refine ⟨(2 : ℂ)⁻¹ • (v + w),?_,?_⟩
  · rw [map_smul,map_add,map_smulₛₗ,map_inv₀,map_ofNat,map_add,← hw,hi,add_comm]
  have hh := congrArg (fun z ↦ (2 : ℂ)⁻¹ • z) (congrArg₂ (· + ·) he he')
  rw [← two_smul ℂ Y,inv_smul_smul₀ two_ne_zero,add_add_add_comm,smul_add,
    ← Finset.sum_add_distrib,Finset.smul_sum] at hh
  rw [map_smul,map_add,hh]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul,smul_smul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
    inv_mul_cancel_left₀ two_ne_zero]

end Langlands.HarishChandra
