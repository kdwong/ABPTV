import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InnerTracePowers
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FinitePowerSums

/-! # Weights on inner-conjugate elements -/

noncomputable section

open Module Finset
open scoped Classical

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V I : Type*} [LieRing s] [LieAlgebra ℂ s]
  [AddCommGroup V] [Module ℂ V] [Fintype I]
  (π : s →ₗ⁅ℂ⁆ End ℂ V) (v : Basis I ℂ V)

/-- Traces of powers in a weight basis.

Blueprint: harish_chandra.inner_weights
-/
theorem trace_weight_powers (H : s) (b : I → ℂ)
    (h : ∀ i, π H (v i) = b i • v i) (m : ℕ) :
    LinearMap.trace ℂ V ((π H) ^ m) = ∑ i, (b i) ^ m := by
  have h₁ (i) : ((π H) ^ m) (v i) = (b i) ^ m • v i := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ',End.mul_apply,ih,map_smul,h,smul_smul,pow_succ]
  rw [LinearMap.trace_eq_matrix_trace ℂ v,Matrix.trace]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,h₁,map_smul,Basis.repr_self,
    Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

/-- Eigenvalues agree on inner-conjugate elements of a Cartan subalgebra.

Blueprint: harish_chandra.inner_weights
-/
theorem inner_weights {H H' : s} (a : s ≃ₗ[ℂ] s) (ha : a ∈ innerGroup s) (he : a H = H')
    {b c : I → ℂ} (hb : ∀ i, π H (v i) = b i • v i) (hc : ∀ i, π H' (v i) = c i • v i)
    (i : I) : ∃ j, b i = c j := by
  have ht (m : ℕ) : ∑ i, (b i) ^ m = ∑ j, (c j) ^ m := by
    rw [← trace_weight_powers π v H b hb,← trace_weight_powers π v H' c hc,
      ← he,inner_trace_powers π a ha]
  have hpos : 0 < #{j | c j = b i} := by
    rw [← finite_power_sums b c ht]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  exact ⟨j,(mem_filter.mp hj).2.symm⟩

end Langlands.HarishChandra
