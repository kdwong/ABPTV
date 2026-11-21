import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Root-length parity in the covering commutator

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
Symmetry of the normalized coroot form gives `tα n = tβ m` for the
opposite Cartan integers. Its parity converts the endpoint commutator
into the normalized integral-form exponent. No root-type or covering
comparison is hidden in this elementary lemma.
-/

namespace Langlands.RealCoveringGroups

private theorem zpow_even_eq_one {E : Type*} [Group E] (z : E) (hz : z ^ 2 = 1)
    {n : ℤ} (hn : (2 : ℤ) ∣ n) : z ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [zpow_mul, show z ^ (2 : ℤ) = 1 by exact_mod_cast hz, one_zpow]

/-- Symmetric root-length weighted Cartan integers give precisely the
commutator exponent selected by the two odd reciprocal lengths. -/
theorem zpow_rootLength_mul_eq_ite {E : Type*} [Group E]
    (z : E) (hz : z ^ 2 = 1) (t s n m : ℤ) (hsym : t * n = s * m) :
    z ^ (t * n) = if ¬ (2 : ℤ) ∣ t ∧ ¬ (2 : ℤ) ∣ s then z ^ n else 1 := by
  classical
  by_cases ht : (2 : ℤ) ∣ t
  · rw [if_neg (by simp [ht])]
    exact zpow_even_eq_one z hz (dvd_mul_of_dvd_left ht n)
  · by_cases hs : (2 : ℤ) ∣ s
    · rw [if_neg (by simp [hs]), hsym]
      exact zpow_even_eq_one z hz (dvd_mul_of_dvd_left hs m)
    · rw [if_pos ⟨ht, hs⟩]
      rcases Int.even_or_odd t with he | ho
      · exact (ht (even_iff_two_dvd.mp he)).elim
      · obtain ⟨k, hk⟩ := ho
        have hk' : t = 2 * k + 1 := by omega
        rw [hk', add_mul, one_mul, zpow_add,
          zpow_even_eq_one z hz (by exact ⟨k * n, mul_assoc 2 k n⟩), one_mul]

open scoped commutatorElement in
/-- Let `x`, `y`, and `z` be elements of a group, with `z ^ 2 = 1` and
`x ^ 2 = z ^ t`. If conjugation by `y` fixes `x` for even `n` and inverts
`x` for odd `n`, their commutator is `z ^ (t * n)`.
This auxiliary group identity is deliberately unmarked. -/
theorem commutatorElement_eq_zpow_of_signed_conjugation
    {E : Type*} [Group E] (x y z : E) (t n : ℤ)
    (hz : z ^ 2 = 1) (hsq : x ^ 2 = z ^ t)
    (hconj : y * x * y⁻¹ = if Even n then x else x⁻¹) :
    ⁅x, y⁆ = z ^ (t * n) := by
  classical
  have hpow : z ^ (t * n) = if Even n then 1 else z ^ t := by
    rw [mul_comm t n,
      zpow_rootLength_mul_eq_ite z hz n 1 t (n * t) (by simp)]
    by_cases hn : Even n
    · simp [hn, even_iff_two_dvd.mp hn]
    · have hd : ¬ (2 : ℤ) ∣ n := fun h ↦ hn (even_iff_two_dvd.mpr h)
      simp [hn, hd]
  rw [hpow]
  by_cases hn : Even n
  · rw [if_pos hn] at hconj ⊢
    have hc : ⁅y, x⁆ = 1 := by
      change (y * x * y⁻¹) * x⁻¹ = 1
      rw [hconj, mul_inv_cancel]
    rw [← commutatorElement_inv, hc, inv_one]
  · rw [if_neg hn] at hconj ⊢
    have hc : ⁅y, x⁆ = (z ^ t)⁻¹ := by
      change (y * x * y⁻¹) * x⁻¹ = (z ^ t)⁻¹
      rw [hconj, ← mul_inv_rev, ← pow_two, hsq]
    rw [← commutatorElement_inv, hc, inv_inv]

end Langlands.RealCoveringGroups

