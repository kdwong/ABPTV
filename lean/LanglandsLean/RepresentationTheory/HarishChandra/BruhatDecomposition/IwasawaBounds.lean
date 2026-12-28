import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Scalar inequalities for the Iwasawa projections -/

noncomputable section

namespace Langlands.RealCoveringGroups.Iwasawa

variable {ι : Type*} [Fintype ι]

/-- The two inequalities for a height from its norm expansion along
the positive split direction.

Blueprint: unitary_shimura.iwasawa_bounds
-/
theorem height_inequalities {x y t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (b r : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (hr : ∀ j, 0 ≤ r j)
    (hx : Real.exp (-d*x) = 1 + ∑ j, b j)
    (hy : Real.exp (-d*y) = 1 + ∑ j, b j * Real.exp (-(r j * t))) :
    x ≤ y ∧ y ≤ 0 := by
  have hu : -d*y ≤ -d*x := by
    rw [← Real.exp_le_exp, hx, hy]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    exact mul_le_of_le_one_right (hb j)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr j) ht)))
  have hl : 0 ≤ -d*y := by
    rw [← Real.exp_le_exp, Real.exp_zero, hy]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hb j) (Real.exp_pos _).le)
  exact ⟨le_of_mul_le_mul_left (by linarith : d*x ≤ d*y) hd,
    le_of_mul_le_mul_left (by linarith : d*y ≤ d*0) hd⟩

variable (ρ ν : ι → ℝ)

/-- A small positive multiple of a dominant weight is bounded by
the strictly dominant minimal half sum on simple coroots.

Blueprint: unitary_shimura.iwasawa_bounds
-/
theorem positive_scale (hρ : ∀ i, 0 < ρ i) (hν : ∀ i, 0 ≤ ν i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, 0 ≤ ρ i - ε * ν i := by
  let d := 1 + ∑ i, ν i / ρ i
  have hd : 1 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    div_nonneg (hν i) (hρ i).le)
  have hpos := lt_of_lt_of_le zero_lt_one hd
  refine ⟨d⁻¹, inv_pos.mpr hpos, inv_le_one_of_one_le₀ hd, fun i ↦ sub_nonneg.mpr ?_⟩
  have hi : ν i / ρ i ≤ ∑ j, ν j / ρ j :=
    Finset.single_le_sum (f := fun j ↦ ν j / ρ j)
      (fun j _ ↦ div_nonneg (hν j) (hρ j).le) (Finset.mem_univ i)
  have hl : ν i / ρ i ≤ d := hi.trans (le_add_of_nonneg_left zero_le_one)
  rw [← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
  exact (div_le_iff₀ (hρ i)).mp hl

/-- A single scalar kernel bounds all contractions at once.

Blueprint: unitary_shimura.iwasawa_bounds
-/
theorem kernel_bound (hν : ∀ i, 0 ≤ ν i) {ε : ℝ} (hε : ε ≤ 1)
    (hρ : ∀ i, 0 ≤ ρ i - ε * ν i)
    (x y : ι → ℝ) (h : ∀ i, x i ≤ y i ∧ y i ≤ 0) :
    Real.exp (∑ i, ((ρ i + ν i) * x i + (ρ i - ν i) * y i)) ≤
      Real.exp (∑ i, (ρ i + ε * ν i) * x i) := by
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ ?_)
  have hx := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hε) (hν i))
    (sub_nonpos.mpr (h i).1)
  have hy := mul_nonpos_of_nonneg_of_nonpos (hρ i) (h i).2
  linarith

end Langlands.RealCoveringGroups.Iwasawa
