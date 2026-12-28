import Mathlib.Analysis.Complex.Basic

/-! # Equality of finite multisets from their power sums -/

open Finset
open scoped Classical

namespace Langlands.HarishChandra

/-- Equality of all moments, including the zeroth, determines each multiplicity.

Blueprint: harish_chandra.finite_power_sums
-/
theorem finite_power_sums {I J : Type*} [Fintype I] [Fintype J] (b : I → ℂ) (c : J → ℂ)
    (h : ∀ m : ℕ, ∑ i, (b i) ^ m = ∑ j, (c j) ^ m) (z : ℂ) :
    #{i | b i = z} = #{j | c j = z} := by
  have he (D : Finset ℂ) (m : ℕ) :
      ∑ i, (b i) ^ m * ∏ d ∈ D, (b i - d) =
      ∑ j, (c j) ^ m * ∏ d ∈ D, (c j - d) := by
    induction D using Finset.induction_on generalizing m with
    | empty => simpa using h m
    | insert x D hx ih =>
      have hr (y : ℂ) :
          y ^ m * ∏ d ∈ insert x D, (y - d) =
          y ^ (m+1) * ∏ d ∈ D, (y - d) - x * (y ^ m * ∏ d ∈ D, (y - d)) := by
        rw [prod_insert hx,pow_succ,← mul_assoc,mul_sub,sub_mul,mul_right_comm (y ^ m) x,
          mul_comm _ x]
      simp only [hr,Finset.sum_sub_distrib,← Finset.mul_sum,ih]
  let D := ((univ.image b) ∪ (univ.image c)).erase z
  have hv {x : ℂ} (hx : x ≠ z → x ∈ D) :
      x ^ 0 * ∏ d ∈ D, (x - d) =
      if x = z then ∏ d ∈ D, (z - d) else 0 := by
    rw [pow_zero,one_mul]
    split
    · next h => rw [h]
    · next h => exact Finset.prod_eq_zero (hx h) (sub_self x)
  have h₁ (i) : b i ≠ z → b i ∈ D := fun hn ↦
    mem_erase.mpr ⟨hn,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  have h₂ (j) : c j ≠ z → c j ∈ D := fun hn ↦
    mem_erase.mpr ⟨hn,mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩
  have hn : ∏ d ∈ D, (z - d) ≠ 0 :=
    prod_ne_zero_iff.mpr fun d hd ↦ sub_ne_zero.mpr (mem_erase.mp hd).1.symm
  have ht := he D 0
  simp only [fun i ↦ hv (h₁ i),fun j ↦ hv (h₂ j),← sum_filter,
    sum_const,nsmul_eq_mul] at ht
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hn ht)

end Langlands.HarishChandra
