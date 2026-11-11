import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-! # Long roots at the ends of a short-root string in type G₂ -/

namespace Langlands.RealCoveringGroups

open RootPairing

variable {ι R M N : Type*} [Finite ι] [Field R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsG2]

/-- Every nonmaximal root in type G₂ has a root of Cartan integer `-3`.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem exists_pairingIn_neg_three_of_short_of_isG2 (B : P.RootPositiveForm ℤ)
    (i : ι) (hi : ∃ j, B.rootLength i < B.rootLength j) :
    ∃ k, P.pairingIn ℤ k i = -3 := by
  obtain ⟨j, hj⟩ := hi
  obtain ⟨k, hk, hnonorth⟩ := P.exists_form_eq_form_and_form_ne_zero B.toInvariantForm i j
  have he : B.rootLength k = B.rootLength j :=
    FaithfulSMul.algebraMap_injective ℤ R
      (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
  have hl : B.rootLength i < B.rootLength k := he.symm ▸ hj
  have hn : P.pairingIn ℤ i k ≠ 0 := by
    intro h
    apply hnonorth
    apply (B.toInvariantForm.apply_root_root_zero_iff i k).mpr
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  have hne : P.root i ≠ P.root k := fun h ↦ (ne_of_lt hl) (congrArg B.rootLength (P.root.injective h))
  have hneg : P.root i ≠ -P.root k := by
    intro h
    have h' : i = P.reflectionPerm k k := P.root.injective
      (by rwa [P.root_reflectionPerm, P.reflection_apply_self])
    exact (ne_of_lt hl) (h' ▸ B.rootLength_reflectionPerm_self k)
  have hm := B.pairingIn_mul_eq_pairingIn_mul_swap i k
  have hi0 := B.rootLength_pos i
  have hk0 := B.rootLength_pos k
  have h₁ := IsG2.pairingIn_mem_zero_one_three (P := P) i k hne hneg
  have h₂ := IsG2.pairingIn_mem_zero_one_three (P := P) k i hne.symm
    (by intro h; apply hneg; rw [h, neg_neg])
  have hpair := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i k hne hneg
  have hk' : P.pairingIn ℤ k i = -3 ∨ P.pairingIn ℤ k i = 3 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂ hpair
    rcases hpair with h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨ha, hb⟩ := h <;> rw [ha, hb] at hm <;> rw [hb] <;> omega
  rcases hk' with h | h
  · exact ⟨k, h⟩
  · exact ⟨P.reflectionPerm k k, by rw [P.pairingIn_reflectionPerm_self_left, h]⟩

/-- A root of Cartan integer `-3` with respect to another root in type G₂
has maximal length.

Blueprint: unitary_shimura.g2_compact_root_string
-/
theorem rootLength_max_of_pairingIn_neg_three_of_isG2 (B : P.RootPositiveForm ℤ)
    {i j : ι} (h : P.pairingIn ℤ i j = -3) (k : ι) :
    B.rootLength k ≤ B.rootLength i := by
  have hp := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  have hs : P.pairingIn ℤ j i = -1 := by
    simpa [h] using hp
  have hm := B.pairingIn_mul_eq_pairingIn_mul_swap i j
  rw [h, hs] at hm
  have hj := B.rootLength_pos j
  have hlt : B.rootLength j < B.rootLength i := by omega
  have hne : B.toInvariantForm.form (P.root j) (P.root j) ≠
      B.toInvariantForm.form (P.root i) (P.root i) := by
    intro he
    apply ne_of_lt hlt
    apply FaithfulSMul.algebraMap_injective ℤ R
    simpa only [RootPositiveForm.toInvariantForm_form, B.algebraMap_rootLength] using he
  rcases B.toInvariantForm.apply_eq_or_of_apply_ne hne k with hk | hk
  · have he : B.rootLength k = B.rootLength j :=
      FaithfulSMul.algebraMap_injective ℤ R
        (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
    exact he.le.trans hlt.le
  · have he : B.rootLength k = B.rootLength i :=
      FaithfulSMul.algebraMap_injective ℤ R
        (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
    exact he.le

end Langlands.RealCoveringGroups
