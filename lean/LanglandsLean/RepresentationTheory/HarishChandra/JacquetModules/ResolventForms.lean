import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphSeminorm

/-! # Forms bounded on all positive resolvent denominators -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {A : End ℂ V} {p : Seminorm ℂ V} {B : ι → End ℂ V} {α : ι → ℝ}

/-- Linear forms with a uniform bound along the positive ray.

Blueprint: harish_chandra.resolvent_forms
-/
def resolventForms (A : End ℂ V) (p : Seminorm ℂ V) : Submodule ℂ (Dual ℂ V) where
  carrier := {f | ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → ∀ x,
    t * ‖f x‖ ≤ D * p (x + (t : ℂ) • A x)}
  zero_mem' := ⟨0,le_rfl,fun t _ x ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨C,hC,hf⟩ ⟨D,hD,hg⟩
    refine ⟨C+D,add_nonneg hC hD,fun t ht x ↦ ?_⟩
    rw [LinearMap.add_apply,add_mul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans
      (by rw [mul_add]; exact add_le_add (hf t ht x) (hg t ht x))
  smul_mem' := by
    rintro z f ⟨D,hD,hf⟩
    refine ⟨‖z‖ * D,mul_nonneg (norm_nonneg _) hD,fun t ht x ↦ ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,norm_mul,mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf t ht x) (norm_nonneg _)

variable (ha : ∀ t : ℝ, 0 ≤ t → ∀ x, p x ≤ p (x + (t : ℂ) • A x))
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v)

include ha

/-- The transpose of the shifted grading has the uniform bound.

Blueprint: harish_chandra.resolvent_control
-/
theorem grading_control (B : ι → End ℂ V) (g : Dual ℂ V)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ v, ‖g v‖ ≤ C * p v) :
    g.comp A ∈ resolventForms A (graphSeminorm p B) := by
  refine ⟨C+C,add_nonneg hC hC,fun t ht v ↦ ?_⟩
  let y := v + (t : ℂ) • A v
  have heq : t * ‖(g.comp A) v‖ = ‖g (y-v)‖ := by
    unfold y
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht.le,LinearMap.comp_apply]
  rw [heq,add_mul,map_sub]
  have h := graph_majorant p B y
  exact (norm_sub_le _ _).trans (add_le_add ((hg y).trans (mul_le_mul_of_nonneg_left h hC))
    ((hg v).trans (mul_le_mul_of_nonneg_left ((ha t ht.le v).trans h) hC)))

include hα hB

/-- The transpose of a strictly negative weight operator has the uniform bound.

Blueprint: harish_chandra.resolvent_control
-/
theorem radical_control (i : ι) (hi : 0 < α i) (g : Dual ℂ V)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ v, ‖g v‖ ≤ C * p v) :
    g.comp (B i) ∈ resolventForms A (graphSeminorm p B) := by
  refine ⟨C / α i,div_nonneg hC hi.le,fun t ht v ↦ ?_⟩
  have hb := (accretive_derivative ha hα hB t ht.le i v).trans (graph_derivative p B i _)
  have hv := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (apply_nonneg p (B i v))).trans hb
  rw [LinearMap.comp_apply,div_mul_eq_mul_div,le_div_iff₀ hi]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg _) ht.le) hi.le).trans ?_
  convert mul_le_mul_of_nonneg_left hv hC using 1
  ring

end Langlands.HarishChandra.Jacquet
