import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAExteriorHighestWeightOrbits
import Mathlib.Order.Interval.Finset.Fin

/-! # The shifted norm on the real orthogonal Grassmannian weights -/

open scoped BigOperators

namespace Langlands.RealCoveringGroups

private def unitWeight {r : ℕ} (i : Fin r) : Fin r → ℤ := Pi.single i 1

/-- The sum of the positive roots in the standard rotation coordinates,
with the short positive roots included in odd dimension.

Blueprint: unitary_shimura.type_a_compact_weight_norm
-/
def typeACompactPositiveRootSum (odd : Bool) (r : ℕ) : Fin r → ℤ :=
  (∑ i : Fin r, ∑ j ∈ Finset.Ioi i,
    ((unitWeight i + unitWeight j) + (unitWeight i - unitWeight j))) +
      if odd then ∑ i : Fin r, unitWeight i else 0

/-- The sum of the paired positive long roots contributes twice the
number of later indices, and each short positive root contributes one.

Blueprint: unitary_shimura.type_a_compact_weight_norm
-/
theorem typeACompactPositiveRootSum_apply {r : ℕ} (odd : Bool) (i : Fin r) :
    typeACompactPositiveRootSum odd r i = 2 * ((r - 1 - i.val : ℕ) : ℤ) +
      (if odd then 1 else 0) := by
  classical
  have hp (j k : Fin r) :
      ((unitWeight j + unitWeight k) + (unitWeight j - unitWeight k)) i =
        if j = i then 2 else 0 := by
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases hj : i = j <;> simp [unitWeight, Pi.single_apply, hj, eq_comm]
  have hl : (∑ j : Fin r, ∑ k ∈ Finset.Ioi j,
      ((unitWeight j + unitWeight k) + (unitWeight j - unitWeight k))) i =
        2 * ((r - 1 - i.val : ℕ) : ℤ) := by
    simp only [Finset.sum_apply, hp, Finset.sum_const]
    rw [Finset.sum_eq_single i]
    · simp [Fin.card_Ioi, mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  have hs : (∑ j : Fin r, unitWeight j) i = 1 := by
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [unitWeight]
    · intro j _ hj
      simp [unitWeight, hj]
    · simp
  simp only [typeACompactPositiveRootSum, Pi.add_apply, hl]
  cases odd <;> simp [hs]

/-- The squared coordinate norm after adding the sum of the positive
compact roots.

Blueprint: unitary_shimura.type_a_compact_weight_norm
-/
def typeACompactWeightNorm {r : ℕ} (odd : Bool) (m : Fin r → ℤ) : ℤ :=
  ∑ i, (m i + typeACompactPositiveRootSum odd r i) ^ 2

/-- Among the even dominant weights supported on exactly the first
`q` coordinates, the shifted norm is minimized by the exterior weight.
Equality determines the absolute values of the coordinates.

Blueprint: unitary_shimura.type_a_compact_weight_norm
-/
theorem typeACompactWeightNorm_exterior_le {r q : ℕ} (odd : Bool) (m : Fin r → ℤ)
    (he : ∀ i, Even (m i)) (hdom : ∀ i j, i < j → |m j| ≤ m i)
    (hodd : odd = true → ∀ i, 0 ≤ m i)
    (hs : ∀ i, m i ≠ 0 ↔ i.val < q) :
    let c := typeAExteriorHighestWeight (l := r) q false
    typeACompactWeightNorm odd c ≤ typeACompactWeightNorm odd m ∧
      (typeACompactWeightNorm odd c = typeACompactWeightNorm odd m ↔
        ∀ i, |m i| = c i) := by
  intro c
  let s := typeACompactPositiveRootSum odd r
  have hs₀ (i : Fin r) : 0 ≤ s i := by
    rw [show s i = _ from typeACompactPositiveRootSum_apply odd i]
    split_ifs <;> positivity
  have hci (i : Fin r) : c i = if i.val < q then 2 else 0 := by
    simp [c, typeAExteriorHighestWeight]
  have hc₀ (i : Fin r) : 0 ≤ c i := by
    rw [hci]
    split_ifs <;> norm_num
  have hsq (i : Fin r) : (m i + s i)^2 = (|m i| + s i)^2 := by
    by_cases hi : 0 ≤ m i
    · rw [abs_of_nonneg hi]
    · have hf : i.val + 1 = r := by
        by_contra hn
        have hlt : i.val + 1 < r := by omega
        let j : Fin r := ⟨i.val + 1, hlt⟩
        exact hi ((abs_nonneg (m j)).trans (hdom i j (by exact Nat.lt_succ_self _)))
      have hord : odd = false := by
        cases odd
        · rfl
        · exact (hi (hodd rfl i)).elim
      have hshift : s i = 0 := by
        change typeACompactPositiveRootSum odd r i = 0
        rw [typeACompactPositiveRootSum_apply, hord, show r - 1 - i.val = 0 by omega]
        norm_num
      rw [hshift, add_zero, add_zero, abs_of_neg (lt_of_not_ge hi), neg_sq]
  have ha (i : Fin r) : c i ≤ |m i| := by
    rw [hci]
    split_ifs with hi
    · have hn := (hs i).mpr hi
      obtain ⟨a, ha⟩ := he i
      by_cases hm : m i < 0
      · rw [abs_of_neg hm]
        omega
      · rw [abs_of_nonneg (le_of_not_gt hm)]
        omega
    · exact abs_nonneg _
  have hle (i : Fin r) : (c i + s i)^2 ≤ (|m i| + s i)^2 :=
    pow_le_pow_left₀ (add_nonneg (hc₀ i) (hs₀ i)) (add_le_add (ha i) le_rfl) 2
  have hlt (i : Fin r) (hi : c i < |m i|) : (c i + s i)^2 < (|m i| + s i)^2 :=
    pow_lt_pow_left₀ (by omega) (add_nonneg (hc₀ i) (hs₀ i)) (by decide : 2 ≠ 0)
  change (∑ i, (c i + s i)^2) ≤ (∑ i, (m i + s i)^2) ∧
    ((∑ i, (c i + s i)^2) = (∑ i, (m i + s i)^2) ↔ ∀ i, |m i| = c i)
  simp_rw [hsq]
  refine ⟨Finset.sum_le_sum (fun i _ ↦ hle i), ?_⟩
  constructor
  · intro h i
    refine le_antisymm ?_ (ha i)
    by_contra! hi
    have hl := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt i hi⟩
    exact (ne_of_lt hl) h
  · intro h
    simp_rw [h]

end Langlands.RealCoveringGroups
