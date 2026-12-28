import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventDense

/-! # The graph seminorm for the opposite derivatives -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {A : End ℂ V} {p : Seminorm ℂ V} {B : ι → End ℂ V} {α : ι → ℝ}

/-- The sum of a seminorm and its pullbacks by a finite family of operators.

Blueprint: harish_chandra.graph_seminorm
-/
def graphSeminorm (p : Seminorm ℂ V) (B : ι → End ℂ V) : Seminorm ℂ V :=
  Seminorm.of (fun v ↦ p v + ∑ i, p (B i v))
    (by
      intro x y
      rw [add_add_add_comm (p x),← Finset.sum_add_distrib]
      exact add_le_add (map_add_le_add p _ _) (Finset.sum_le_sum fun i _ ↦ by
        rw [map_add]; exact map_add_le_add p _ _))
    (by
      intro a x
      simp only [map_smul,map_smul_eq_mul,mul_add,Finset.mul_sum])

/-- The original seminorm is dominated by the graph seminorm.

Blueprint: harish_chandra.graph_accretive
-/
theorem graph_majorant (p : Seminorm ℂ V) (B : ι → End ℂ V) (v : V) :
    p v ≤ graphSeminorm p B v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _)

/-- The graph seminorm controls each derivative.

Blueprint: harish_chandra.graph_accretive
-/
theorem graph_derivative (p : Seminorm ℂ V) (B : ι → End ℂ V) (i : ι) (v : V) :
    p (B i v) ≤ graphSeminorm p B v := by
  change _ ≤ p v + ∑ j, p (B j v)
  exact (Finset.single_le_sum (f := fun j ↦ p (B j v)) (fun _ _ ↦ apply_nonneg p _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (apply_nonneg _ _))

variable (ha : ∀ t : ℝ, 0 ≤ t → ∀ x, p x ≤ p (x + (t : ℂ) • A x))
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v)

include ha hα hB

omit [Fintype ι] in
/-- Accretivity gives the stronger estimate for a derivative of negative weight.

Blueprint: harish_chandra.graph_accretive
-/
theorem accretive_derivative (t : ℝ) (ht : 0 ≤ t) (i : ι) (v : V) :
    (1+t*α i) * p (B i v) ≤ p (B i (v + (t : ℂ) • A v)) := by
  let c := 1+t*α i
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hα i))
  refine (mul_le_mul_of_nonneg_left (ha (t/c) (div_nonneg ht hc.le) (B i v)) hc.le).trans ?_
  have hc' : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]
  conv_lhs => lhs; rw [← hc']
  rw [← map_smul_eq_mul,smul_add,smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ hc.ne']
  rw [map_add (B i),map_smul (B i),hB,smul_add,smul_smul]
  unfold c
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,add_smul,one_smul,add_right_comm,
    add_assoc]

/-- Accretivity for the graph seminorm.

Blueprint: harish_chandra.graph_accretive
-/
theorem graph_accretive (t : ℝ) (ht : 0 ≤ t) (v : V) :
    graphSeminorm p B v ≤ graphSeminorm p B (v + (t : ℂ) • A v) := by
  refine add_le_add (ha t ht v) (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (le_mul_of_one_le_left (apply_nonneg _ _) (le_add_of_nonneg_right
    (mul_nonneg ht (hα i)))).trans (accretive_derivative ha hα hB t ht i v)

end Langlands.HarishChandra.Jacquet
