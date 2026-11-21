import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path connectedness of the two unit quadrics

Each quadric is the image of a product of a unit sphere and
the coordinate space of the opposite sign.
-/

noncomputable section

namespace Langlands.ClassicalAndExceptionalGroups

variable {I J : Type*} [Fintype I] [Fintype J]

local notation "q" =>
  QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : I ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))

/-- The signed diagonal quadratic form in the two coordinate spaces. -/
theorem signatureQuadric_apply (v : I ⊕ J → ℝ) :
    q v = (∑ i, v (Sum.inl i) ^ 2) - ∑ j, v (Sum.inr j) ^ 2 := by
  simp [QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, sub_eq_add_neg, pow_two]

/-- The level-one quadric of the diagonal quadratic form is path connected
if the positive coordinate space has dimension at least two.

Blueprint: classical_and_exceptional_groups.split_unit_quadrics
-/
theorem isPathConnected_positive_unit_quadric (hI : 1 < Fintype.card I) :
    IsPathConnected {v : I ⊕ J → ℝ | q v = 1} := by
  let E := EuclideanSpace ℝ I
  let r (y : J → ℝ) := Real.sqrt (1 + ∑ j, y j ^ 2)
  have hr (y : J → ℝ) : 0 < r y :=
    Real.sqrt_pos.2 (by positivity)
  have hr_sq (y : J → ℝ) : r y ^ 2 = 1 + ∑ j, y j ^ 2 :=
    Real.sq_sqrt (by positivity)
  let f (z : E × (J → ℝ)) : I ⊕ J → ℝ :=
    Sum.elim (fun i ↦ r z.2 * z.1 i) z.2
  have hrf : Continuous (r : (J → ℝ) → ℝ) := by
    dsimp [r]
    fun_prop
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (hrf.comp continuous_snd).mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
    | inr j => exact (continuous_apply j).comp continuous_snd
  have hs : IsPathConnected (Metric.sphere (0 : E) 1) := by
    apply isPathConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast hI
  have himage : f '' (Metric.sphere (0 : E) 1 ×ˢ (Set.univ : Set (J → ℝ))) =
      {v : I ⊕ J → ℝ | q v = 1} := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
      have hn : ∑ i, (x i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp hx]
        norm_num
      change q (f (x, y)) = 1
      rw [signatureQuadric_apply]
      change (∑ i, (r y * x i) ^ 2) - ∑ j, y j ^ 2 = 1
      simp only [mul_pow, ← Finset.mul_sum, hn, mul_one, hr_sq]
      ring
    · intro hv
      let x : E := WithLp.toLp 2 fun i ↦ v (Sum.inl i)
      let y : J → ℝ := fun j ↦ v (Sum.inr j)
      have hn : ‖x‖ ^ 2 = r y ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, hr_sq]
        change (∑ i, v (Sum.inl i) ^ 2) = 1 + ∑ j, v (Sum.inr j) ^ 2
        have h := signatureQuadric_apply v
        rw [show q v = 1 from hv] at h
        linarith
      have hnx : ‖x‖ = r y := by
        nlinarith only [hn, norm_nonneg x, hr y]
      refine ⟨((r y)⁻¹ • x, y), ⟨?_, Set.mem_univ _⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hr y), hnx, inv_mul_cancel₀ (hr y).ne']
      · funext i
        cases i with
        | inl i =>
          change r y * ((r y)⁻¹ * v (Sum.inl i)) = v (Sum.inl i)
          rw [← mul_assoc, mul_inv_cancel₀ (hr y).ne', one_mul]
        | inr j => rfl
  rw [← himage]
  exact (hs.prod isPathConnected_univ).image hf

/-- The level-minus-one quadric of the diagonal quadratic form is path
connected if the negative coordinate space has dimension at least two.

Blueprint: classical_and_exceptional_groups.split_unit_quadrics
-/
theorem isPathConnected_negative_unit_quadric (hJ : 1 < Fintype.card J) :
    IsPathConnected {v : I ⊕ J → ℝ | q v = -1} := by
  let f (v : J ⊕ I → ℝ) (i : I ⊕ J) := v (Sum.swap i)
  have hf : Continuous f := continuous_pi fun i ↦ continuous_apply (Sum.swap i)
  have heq : f '' {v : J ⊕ I → ℝ |
      QuadraticMap.weightedSumSquares ℝ
        (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : I ↦ (-1 : ℝ))) v = 1} =
      {v : I ⊕ J → ℝ | q v = -1} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := signatureQuadric_apply x
      rw [Set.mem_ofPred_eq, signatureQuadric_apply]
      change (∑ i, x (Sum.inr i) ^ 2) - ∑ j, x (Sum.inl j) ^ 2 = -1
      rw [Set.mem_ofPred_eq] at hx
      linarith
    · intro hv
      let x : J ⊕ I → ℝ := fun i ↦ v (Sum.swap i)
      refine ⟨x, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, signatureQuadric_apply]
        change (∑ j, v (Sum.inr j) ^ 2) - ∑ i, v (Sum.inl i) ^ 2 = 1
        have h := signatureQuadric_apply v
        rw [Set.mem_ofPred_eq] at hv
        linarith
      · funext i
        cases i <;> rfl
  rw [← heq]
  exact (isPathConnected_positive_unit_quadric (J := I) hJ).image hf

end Langlands.ClassicalAndExceptionalGroups
