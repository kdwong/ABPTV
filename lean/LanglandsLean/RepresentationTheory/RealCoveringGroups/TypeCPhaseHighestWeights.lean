import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Positive root shifts of nonzero spherical phase weights in type C -/

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [DecidableEq ι]

/-- Adding a positive coordinate difference to a nonzero tuple with entries
zero or two violates one of the type C level-two weight bounds, provided the
entries are ordered so that the coordinate increased has the larger entry.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_positiveRootShift_violates_phaseLevel
    (m : ι → ℤ) (hm : ∀ k, m k = 0 ∨ m k = 2) (hpos : ∃ k, m k = 2)
    (i j : ι) (hij : i ≠ j) (horder : m j ≤ m i) :
    let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    ¬ ((∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2) := by
  let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
  change ¬ ((∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2)
  intro ⟨hb, hd⟩
  rcases hm i with hi | hi
  · have hj : m j = 0 := by have he := hm j; omega
    obtain ⟨k, hk⟩ := hpos
    have hki : k ≠ i := fun h ↦ by rw [h, hi] at hk; omega
    have hkj : k ≠ j := fun h ↦ by rw [h, hj] at hk; omega
    have hwj : w j = -1 := by simp [w, hj, Pi.single_eq_of_ne hij.symm]
    have hwk : w k = 2 := by simp [w, hk, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    have h := (abs_le.mp (hd k j)).2
    omega
  · have hwi : w i = 3 := by simp [w, hi, Pi.single_eq_of_ne hij]
    have h := (abs_le.mp (hb i)).2
    omega

omit [DecidableEq ι] in
/-- An integral type C weight with level at most two and zero total weight
has entries in $\{-1,0,1\}$.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_phaseWeight_entries_of_sum_eq_zero [Fintype ι]
    (m : ι → ℤ) (hb : ∀ i, |m i| ≤ 2) (hd : ∀ i j, |m i - m j| ≤ 2)
    (ht : ∑ i, m i = 0) : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1 := by
  intro i
  have hpos : m i ≠ 2 := by
    intro hi
    have hnonneg (j : ι) : 0 ≤ m j := by
      have h := (abs_le.mp (hd i j)).2
      omega
    have h := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    rw [ht, hi] at h
    omega
  have hneg : m i ≠ -2 := by
    intro hi
    have hnonneg (j : ι) : 0 ≤ -m j := by
      have h := (abs_le.mp (hd j i)).2
      omega
    have h := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, ht, hi] at h
    omega
  have h := abs_le.mp (hb i)
  omega

omit [DecidableEq ι] in
/-- The positive and negative supports of an integral type C weight of
level at most two and total weight zero have equal cardinalities.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_phaseWeight_card_supports_of_sum_eq_zero [Fintype ι]
    (m : ι → ℤ) (hb : ∀ i, |m i| ≤ 2) (hd : ∀ i j, |m i - m j| ≤ 2)
    (ht : ∑ i, m i = 0) :
    (Finset.univ.filter fun i ↦ m i = 1).card =
      (Finset.univ.filter fun i ↦ m i = -1).card := by
  have hcoord (i : ι) : m i = (if m i = 1 then 1 else 0) - (if m i = -1 then 1 else 0) := by
    rcases typeC_phaseWeight_entries_of_sum_eq_zero m hb hd ht i with h | h | h <;> simp [h]
  have hsum : ∑ i, m i = (∑ i, if m i = 1 then (1 : ℤ) else 0) -
      (∑ i, if m i = -1 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ hcoord i)
  rw [Finset.sum_boole, Finset.sum_boole, ht] at hsum
  omega

end Langlands.RealCoveringGroups
