import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Simple coroot inequalities in type B

All coordinates in this file are real. The passage from the real-coordinate
block of a complex parameter to its type-B Levi is a separate assertion.
-/

open scoped BigOperators

namespace Langlands.RealCoveringGroups

/-- The simple type-B coroot pairings are the adjacent differences
and twice the last coordinate. -/
theorem typeB_simple_coroot_violation_iff {r : ℕ} (ν : Fin (r + 1) → ℝ) :
    ((∃ i : Fin r, 1 < ν i.castSucc - ν i.succ) ∨ 1 < 2 * ν (Fin.last r)) ↔
      ((∃ i : Fin r, 1 < ν i.castSucc - ν i.succ) ∨ 1 / 2 < ν (Fin.last r)) := by
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Adjacent differences telescope, with every endpoint retained. -/
theorem sum_adjacent_differences {r : ℕ} (ν : Fin (r + 1) → ℝ) :
    ∑ i : Fin r, (ν i.castSucc - ν i.succ) = ν 0 - ν (Fin.last r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i ↦ ν i.castSucc)
    have hcomm (i : Fin r) : i.succ.castSucc = i.castSucc.succ := by ext; rfl
    simp only [Fin.castSucc_zero, hcomm] at h
    rw [h]
    simp only [Fin.succ_last]
    ring

/-- The type-B FPP bounds imply the weak endpoint bound r - 1/2. -/
theorem typeB_first_coordinate_le {r : ℕ} (ν : Fin (r + 1) → ℝ)
    (hgap : ∀ i : Fin r, ν i.castSucc - ν i.succ ≤ 1)
    (hlast : ν (Fin.last r) ≤ 1 / 2) : ν 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ) := by
  have hsum : ∑ i : Fin r, (ν i.castSucc - ν i.succ) ≤ (r : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hgap i
      _ = _ := by simp
  rw [sum_adjacent_differences ν] at hsum
  push_cast
  linarith

/-- A strict violation of the endpoint bound forces a strict simple
coroot violation; equality is not excluded. -/
theorem typeB_violation_of_first_coordinate_gt {r : ℕ} (ν : Fin (r + 1) → ℝ)
    (h : (r + 1 : ℕ) - (1 / 2 : ℝ) < ν 0) :
    (∃ i : Fin r, 1 < ν i.castSucc - ν i.succ) ∨ 1 / 2 < ν (Fin.last r) := by
  by_contra! hn
  exact (not_le_of_gt h) (typeB_first_coordinate_le ν hn.1 hn.2)

/-- A positive coroot with a nonzero coefficient on a violated simple
coroot has pairing strictly greater than one. -/
theorem one_lt_sum_coroot_pairing {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (i : ι) (hc : 1 ≤ c i) (hi : 1 < ν i) :
    1 < ∑ j, (c j : ℝ) * ν j := by
  classical
  have hci : (1 : ℝ) ≤ c i := by exact_mod_cast hc
  have hterm : ν i ≤ (c i : ℝ) * ν i := by nlinarith [hν i]
  have hsum : (c i : ℝ) * ν i ≤ ∑ j, (c j : ℝ) * ν j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hν j))
      (Finset.mem_univ i)
  exact hi.trans_le (hterm.trans hsum)

/-- Every outside-Levi coroot grows at a strictly positive rate when
the deformation direction is one on the removed simple coroots. -/
theorem one_le_sum_coroot_direction {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (η : ι → ℝ) (hη : ∀ i, 0 ≤ η i)
    (i : ι) (hc : 1 ≤ c i) (hi : η i = 1) :
    1 ≤ ∑ j, (c j : ℝ) * η j := by
  classical
  have hsum : (c i : ℝ) * η i ≤ ∑ j, (c j : ℝ) * η j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hη j))
      (Finset.mem_univ i)
  rw [hi, mul_one] at hsum
  exact (show (1 : ℝ) ≤ c i by exact_mod_cast hc).trans hsum

/-- The indicator of the violated simple coroots is invariant under
any opposition permutation preserving the dominant parameter. -/
theorem violated_direction_opposition_invariant {ι : Type*}
    (ν : ι → ℝ) (op : Equiv.Perm ι) (hν : ∀ i, ν (op i) = ν i) :
    ∀ i, (if 1 < ν (op i) then (1 : ℝ) else 0) = if 1 < ν i then 1 else 0 := by
  intro i
  rw [hν i]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.typeB_simple_coroot_violation_iff
#print axioms Langlands.RealCoveringGroups.typeB_first_coordinate_le
#print axioms Langlands.RealCoveringGroups.typeB_violation_of_first_coordinate_gt
#print axioms Langlands.RealCoveringGroups.one_lt_sum_coroot_pairing
