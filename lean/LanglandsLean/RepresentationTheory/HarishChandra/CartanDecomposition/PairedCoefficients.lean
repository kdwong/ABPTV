import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Set.Finite.Lattice

/-! # Skew coefficients and a common scaling of the regular direction -/

noncomputable section

open scoped InnerProductSpace Classical
open Module NormedSpace

namespace Langlands.HarishChandra.Casimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : Submodule ℝ V) (D : V →ₗ[ℝ] V)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] (Z X : I → V) (s : I → ℝ) (h : I) (H : V)

set_option maxHeartbeats 1550000 in
/-- Determine the diagonal coefficients using self-adjointness on the paired directions.

Blueprint: harish_chandra.paired_coefficients
-/
theorem paired_coefficients (hd : D.IsSymmetric) (hD : H = 0 → D = 0)
    (ho : ∀ i, Z i ≠ 0 → ∀ j, ⟪Z i,Z j⟫_ℝ = if i = j then 1 else 0)
    (hx : ∀ i, X i ∈ W) (he : ∀ v ∈ W, ∑ i, ⟪X i,v⟫_ℝ • X i = v)
    (hs : ∀ i, 0 ≤ s i) (hX : ∀ i, D (X i) = -s i • Z i)
    (h₀ : ∀ i, s i = 0 → Z i = 0 ∨ X i = 0)
    (A : I → V → V) (hw : ∀ i, ∀ x ∈ W, A i x ∈ W)
    (ha : ∀ i, ∀ x ∈ W, ∀ y ∈ W, ⟪x,A i y⟫_ℝ = -⟪A i x,y⟫_ℝ)
    (hh : ∀ i, A i (X h) = ‖H‖⁻¹ • -D (Z i)) :
    ∃ (a : I → I → I → ℝ) (t : ℝ), 0 < t ∧
      (∀ i j, A i (X j) = ∑ k, a i j k • X k) ∧
      (∀ i j k, a i j k = -a i k j) ∧ (∀ i k, i ≠ k → a i h k = 0) ∧
      ∀ i, 1 ≤ 2 * (t * a i h i) ∨ (a i h i = 0 ∧ (Z i = 0 ∨ X i = 0)) := by
  let a (i j k : I) := ⟪X k,A i (X j)⟫_ℝ
  have hc (i k) : a i h k = ‖H‖⁻¹ * (s k * ⟪Z k,Z i⟫_ℝ) := by
    unfold a
    rw [hh,real_inner_smul_right,inner_neg_right,← hd _ _,hX,real_inner_smul_left,
      neg_mul,neg_neg]
  obtain ⟨c,hc'⟩ := (Set.finite_range fun i ↦ 1 / (2 * a i h i)).bddAbove
  let t := max 1 c
  have ht : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a,t,ht,fun i j ↦ (he _ (hw i _ (hx j))).symm,fun i j k ↦ ?_,fun i k h ↦ ?_,
    fun i ↦ ?_⟩
  · unfold a
    rw [ha i _ (hx k) _ (hx j),real_inner_comm (A i (X k))]
  · rw [hc]
    by_cases hz : Z k = 0
    · rw [hz,inner_zero_left,mul_zero,mul_zero]
    rw [ho k hz,if_neg (Ne.symm h),mul_zero,mul_zero]
  by_cases hz : Z i = 0
  · exact Or.inr ⟨by rw [hc,hz,inner_zero_left,mul_zero,mul_zero],Or.inl hz⟩
  by_cases hs' : s i = 0
  · exact Or.inr ⟨by rw [hc,hs',zero_mul,mul_zero],h₀ i hs'⟩
  have hn : H ≠ 0 := by
    intro he'
    have hk := hX i
    rw [hD he',LinearMap.zero_apply] at hk
    exact hz ((smul_eq_zero.mp hk.symm).resolve_left (neg_ne_zero.mpr hs'))
  have hp : 0 < a i h i := by
    rw [hc,ho i hz,if_pos rfl,mul_one]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (lt_of_le_of_ne (hs i) (Ne.symm hs'))
  have hl : 1 / (2 * a i h i) ≤ t := le_trans (hc' (Set.mem_range_self i)) (le_max_right _ _)
  left
  rw [mul_left_comm]
  exact (div_le_iff₀ (mul_pos zero_lt_two hp)).mp hl

end Langlands.HarishChandra.Casimir
