import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Irreducible

/-!
# Weyl orbits of roots of equal length

Home node: `root_data.weyl_orbits_by_root_length`.
The root pairing, its Weyl group, and the positive root form are Mathlib's
existing objects. No additional notion of a root-system type is introduced.
-/

noncomputable section

open Set Submodule RootPairing

namespace Langlands.RootData

variable {ι R M N : Type*} [Field R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι]
  (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (B : P.RootPositiveForm ℤ)

omit [P.IsRootSystem] [P.IsReduced] in
private theorem exists_weylGroup_smul_root_eq_of_nonorthogonal
    (i j : ι) (hlen : B.rootLength i = B.rootLength j)
    (hn : P.pairingIn ℤ i j ≠ 0) :
    ∃ g : P.weylGroup, g • P.root i = P.root j := by
  by_cases he : P.root i = P.root j
  · exact ⟨1, by simpa only [one_smul] using he⟩
  by_cases hneg : P.root i = -P.root j
  · refine ⟨weylGroup.ofIdx P i, ?_⟩
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply_self]
    simpa only [neg_neg] using congrArg Neg.neg hneg
  have hsmall : P.pairingIn ℤ i j ∈ ({-1, 0, 1} : Set ℤ) := by
    by_contra h
    have hlt := B.rootLength_lt_of_pairingIn_notMem he hneg h
    omega
  have hji : P.pairingIn ℤ j i = P.pairingIn ℤ i j := by
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap i j
    rw [hlen] at h
    exact mul_right_cancel₀ (ne_of_gt (B.rootLength_pos j)) h
  have hsign : P.pairingIn ℤ i j = -1 ∨ P.pairingIn ℤ i j = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
    tauto
  rcases hsign with hm | hm
  · have hmR : P.pairing i j = (-1 : R) := by
      rw [← P.algebraMap_pairingIn ℤ, hm]
      simp
    have hnR : P.pairing j i = (-1 : R) := by
      rw [← P.algebraMap_pairingIn ℤ, hji, hm]
      simp
    refine ⟨weylGroup.ofIdx P i * weylGroup.ofIdx P j, ?_⟩
    simp only [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul]
    rw [P.reflection_apply_root, hmR, map_sub, map_smul,
      P.reflection_apply_self, P.reflection_apply_root, hnR]
    module
  · have hmR : P.pairing i j = (1 : R) := by
      rw [← P.algebraMap_pairingIn ℤ, hm]
      simp
    have hnR : P.pairing j i = (1 : R) := by
      rw [← P.algebraMap_pairingIn ℤ, hji, hm]
      simp
    have hinner : (weylGroup.ofIdx P i * weylGroup.ofIdx P j) • P.root i =
        -P.root j := by
      simp only [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul]
      rw [P.reflection_apply_root, hmR, map_sub, map_smul,
        P.reflection_apply_self, P.reflection_apply_root, hnR]
      module
    refine ⟨weylGroup.ofIdx P j * (weylGroup.ofIdx P i * weylGroup.ofIdx P j), ?_⟩
    rw [mul_smul, hinner, smul_neg, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, P.reflection_apply_self, neg_neg]

set_option backward.isDefEq.respectTransparency false in
/-- In a finite irreducible reduced crystallographic root system, two roots are
in the same Weyl orbit exactly when their squared root lengths agree.

Blueprint: root_data.weyl_orbits_by_root_length
-/
theorem exists_weylGroup_smul_root_eq_iff_rootLength_eq [P.IsIrreducible] (i j : ι) :
    (∃ g : P.weylGroup, g • P.root i = P.root j) ↔ B.rootLength i = B.rootLength j := by
  constructor
  · rintro ⟨g, hg⟩
    apply FaithfulSMul.algebraMap_injective ℤ R
    have h := RootPairing.InvariantForm.apply_weylGroup_smul
      (B := B.toInvariantForm) P g (P.root i) (P.root i)
    rw [hg] at h
    simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using h.symm
  · intro hlen
    have hne : ∃ g : P.weylGroup,
        B.form (P.root j) (g • P.root i) ≠ 0 := by
      by_contra! h
      have hspan : span R (MulAction.orbit P.weylGroup (P.root i)) ≤
          LinearMap.ker (B.form (P.root j)) := by
        apply span_le.mpr
        intro x hx
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
        exact h g
      have hj : P.root j ∈ span R (MulAction.orbit P.weylGroup (P.root i)) := by
        rw [P.span_orbit_eq_top]
        exact Submodule.mem_top
      have hz : B.form (P.root j) (P.root j) = 0 := hspan hj
      have hzero : B.rootLength j = 0 := FaithfulSMul.algebraMap_injective ℤ R
        (by simpa only [B.algebraMap_rootLength, map_zero] using hz)
      exact (ne_of_gt (B.rootLength_pos j)) hzero
    obtain ⟨g, hg⟩ := hne
    let k := P.weylGroupToPerm g i
    have hgroot : g • P.root i = P.root k := P.weylGroup_apply_root g i
    rw [hgroot] at hg
    have hlenk : B.rootLength k = B.rootLength i := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      have h := RootPairing.InvariantForm.apply_weylGroup_smul
        (B := B.toInvariantForm) P g (P.root i) (P.root i)
      rw [hgroot] at h
      simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using h
    have hn : P.pairingIn ℤ j k ≠ 0 := by
      intro hz
      apply hg
      apply (B.toInvariantForm.apply_root_root_zero_iff j k).mpr
      rw [← P.algebraMap_pairingIn ℤ, hz, map_zero]
    obtain ⟨v, hv⟩ := exists_weylGroup_smul_root_eq_of_nonorthogonal
      P B j k (hlenk.trans hlen).symm hn
    refine ⟨v⁻¹ * g, ?_⟩
    rw [mul_smul, hgroot, ← hv, inv_smul_smul]

end Langlands.RootData
