import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Positive root shifts of nonzero spherical phase weights in type C -/

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [DecidableEq ι]

/-- Adding a positive coordinate difference to a decreasing nonzero tuple
with entries zero and a fixed signed value of magnitude two violates a
coordinate or coordinate-difference bound of two. -/
theorem typeC_signedRootShift_violates_phaseLevel
    (positive : Bool) (m : ι → ℤ)
    (hm : ∀ k, m k = 0 ∨ m k = if positive then 2 else -2)
    (hne : ∃ k, m k = if positive then 2 else -2)
    (i j : ι) (hij : i ≠ j) (horder : m j ≤ m i) :
    let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    ¬ ((∀ k, |w k| ≤ 2) ∧ ∀ k l, |w k - w l| ≤ 2) := by
  intro w ⟨hb, hd⟩
  obtain ⟨k, hk⟩ := hne
  have hi := hm i
  have hj := hm j
  have hbi := abs_le.mp (hb i)
  have hbj := abs_le.mp (hb j)
  have hdik := abs_le.mp (hd i k)
  have hdkj := abs_le.mp (hd k j)
  cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi hj hk <;>
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp_all [w, Pi.single_apply] <;> omega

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
  exact typeC_signedRootShift_violates_phaseLevel true m hm hpos i j hij horder

omit [DecidableEq ι] in
/-- An integral type C weight with level at most two and zero total weight
has entries in $\{-1,0,1\}$.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_phaseWeight_entries_of_sum_eq_zero [Fintype ι]
    (m : ι → ℤ) (hb : ∀ i, |m i| ≤ 2) (hd : ∀ i j, |m i - m j| ≤ 2)
    (ht : ∑ i, m i = 0) : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1 := by
  intro i
  have hnot (w : ι → ℤ) (hw : ∀ j k, |w j - w k| ≤ 2) (htw : ∑ j, w j = 0) : w i ≠ 2 := by
    intro hi
    have h := Finset.single_le_sum (fun j _ ↦ show 0 ≤ w j from by
      have := (abs_le.mp (hw i j)).2; omega) (Finset.mem_univ i)
    rw [htw, hi] at h; omega
  have hpos := hnot m hd ht
  have hneg := hnot (-m) (fun j k ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hd j k)
    (by simp only [Pi.neg_apply, Finset.sum_neg_distrib, ht, neg_zero])
  change -m i ≠ 2 at hneg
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
