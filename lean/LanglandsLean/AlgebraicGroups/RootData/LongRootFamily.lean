import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# A short root in a selected orthogonal longer-root plane

Home node: `root_data.short_roots_in_long_orthogonal_families`.
-/

noncomputable section

open Set Submodule RootPairing

namespace Langlands.RootData

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] [Fintype ι]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

omit [P.IsRootSystem] [P.IsReduced] in
private theorem pairing_sign_of_double_rootLength
    (B : P.RootPositiveForm ℤ) (i j : ι)
    (hlen : B.rootLength j = 2 * B.rootLength i)
    (hn : P.pairingIn ℤ i j ≠ 0) :
    (P.pairingIn ℤ i j = 1 ∨ P.pairingIn ℤ i j = -1) ∧
      P.pairingIn ℤ j i = 2 * P.pairingIn ℤ i j := by
  have hi := B.rootLength_pos i
  have hlt : B.rootLength i < B.rootLength j := by omega
  have he : P.root i ≠ P.root j :=
    fun h ↦ (ne_of_lt hlt) (congrArg B.rootLength (P.root.injective h))
  have hneg : P.root i ≠ -P.root j := by
    intro h
    have hij : i = P.reflectionPerm j j := P.root.injective
      (by rwa [P.root_reflectionPerm, P.reflection_apply_self])
    exact (ne_of_lt hlt) (hij ▸ B.rootLength_reflectionPerm_self j)
  have hsmall : P.pairingIn ℤ i j ∈ ({-1, 0, 1} : Set ℤ) := by
    by_contra h
    have hwrong := B.rootLength_lt_of_pairingIn_notMem he hneg h
    omega
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
    tauto
  · have h := B.pairingIn_mul_eq_pairingIn_mul_swap i j
    rw [hlen, ← mul_assoc, mul_comm (P.pairingIn ℤ i j) 2] at h
    exact mul_right_cancel₀ hi.ne' h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A root whose squared length is half that of every member of the selected
orthogonal family is a signed half-sum of two distinct selected roots,
provided every root is nonorthogonal to some selected root.

Blueprint: root_data.short_roots_in_long_orthogonal_families
-/
theorem exists_signed_half_sum_in_orthogonal_family
    (S : Finset ι) (hS : (↑S : Set ι).Pairwise (fun i j ↦ P.pairing i j = 0))
    (hnoorth : ∀ i, ∃ j ∈ S, P.pairing i j ≠ 0)
    (α : ι) (hlen : ∀ j ∈ S,
      (P.posRootForm ℤ).rootLength j = 2 * (P.posRootForm ℤ).rootLength α) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ r s : ℝ,
      (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
        (2 : ℝ) • P.root α = r • P.root u + s • P.root v := by
  classical
  let B := P.posRootForm ℤ
  obtain ⟨u, hu, hαu⟩ := hnoorth α
  have hαuZ : P.pairingIn ℤ α u ≠ 0 := by
    intro hz
    apply hαu
    rw [← P.algebraMap_pairingIn ℤ, hz, map_zero]
  obtain ⟨hm, hmu⟩ := pairing_sign_of_double_rootLength P B α u (hlen u hu) hαuZ
  let m := P.pairingIn ℤ α u
  have hmR : P.pairing α u = (m : ℝ) := (P.algebraMap_pairingIn ℤ α u).symm
  have hmuR : P.pairing u α = 2 * (m : ℝ) := by
    rw [← P.algebraMap_pairingIn ℤ, hmu]
    norm_num [m]
  let w := P.reflectionPerm α u
  have hw : P.root w = P.root u - (2 * (m : ℝ)) • P.root α := by
    rw [show P.root w = P.reflection α (P.root u) from P.root_reflectionPerm α u,
      P.reflection_apply]
    change P.root u - P.pairing u α • P.root α = _
    rw [hmuR]
  have hwu : P.pairing w u = 0 := by
    change P.coroot' u (P.root w) = 0
    rw [hw, map_sub, map_smul]
    change P.pairing u u - (2 * (m : ℝ)) * P.pairing α u = 0
    rw [P.pairing_same, hmR]
    rcases hm with hm | hm <;> norm_num [m, hm]
  obtain ⟨v, hv, hwv⟩ := hnoorth w
  have huv : u ≠ v := by
    intro h
    subst v
    exact hwv hwu
  have huv0 : P.pairing u v = 0 := hS hu hv huv
  have hαv : P.pairing α v ≠ 0 := by
    intro hz
    apply hwv
    change P.coroot' v (P.root w) = 0
    rw [hw, map_sub, map_smul]
    change P.pairing u v - (2 * (m : ℝ)) * P.pairing α v = 0
    rw [huv0, hz, mul_zero, sub_self]
  have hαvZ : P.pairingIn ℤ α v ≠ 0 := by
    intro hz
    apply hαv
    rw [← P.algebraMap_pairingIn ℤ, hz, map_zero]
  obtain ⟨hn, _⟩ := pairing_sign_of_double_rootLength P B α v (hlen v hv) hαvZ
  let n := P.pairingIn ℤ α v
  have hnR : P.pairing α v = (n : ℝ) := (P.algebraMap_pairingIn ℤ α v).symm
  let a : ℝ := B.rootLength α
  have haa : B.form (P.root α) (P.root α) = a := (B.algebraMap_rootLength α).symm
  have huu : B.form (P.root u) (P.root u) = 2 * a := by
    rw [← B.algebraMap_rootLength, hlen u hu]
    norm_num [a, B]
  have hvv : B.form (P.root v) (P.root v) = 2 * a := by
    rw [← B.algebraMap_rootLength, hlen v hv]
    norm_num [a, B]
  have hau : B.form (P.root α) (P.root u) = (m : ℝ) * a := by
    have h := B.two_mul_apply_root_root α u
    rw [hmR, huu] at h
    nlinarith only [h]
  have hav : B.form (P.root α) (P.root v) = (n : ℝ) * a := by
    have h := B.two_mul_apply_root_root α v
    rw [hnR, hvv] at h
    nlinarith only [h]
  have hua : B.form (P.root u) (P.root α) = (m : ℝ) * a :=
    (B.symm.eq _ _).trans hau
  have hva : B.form (P.root v) (P.root α) = (n : ℝ) * a :=
    (B.symm.eq _ _).trans hav
  have huvB : B.form (P.root u) (P.root v) = 0 :=
    (B.toInvariantForm.apply_root_root_zero_iff u v).mpr huv0
  have hvuB : B.form (P.root v) (P.root u) = 0 := (B.symm.eq _ _).trans huvB
  let z := (2 : ℝ) • P.root α - (m : ℝ) • P.root u - (n : ℝ) • P.root v
  have hzz : B.form z z = 0 := by
    simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      haa, huu, hvv, hau, hav, hua, hva, huvB, hvuB, smul_eq_mul]
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> norm_num [m, n, hm, hn] <;> ring
  have hzspan : z ∈ P.rootSpan ℝ := by
    change (2 : ℝ) • P.root α - (m : ℝ) • P.root u - (n : ℝ) • P.root v ∈
      Submodule.span ℝ (Set.range P.root)
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩))
  have hz : z = 0 := P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hzspan hzz
  refine ⟨u, hu, v, hv, huv, (m : ℝ), (n : ℝ), ?_, ?_, ?_⟩
  · rcases hm with hm | hm <;> norm_num [m, hm]
  · rcases hn with hn | hn <;> norm_num [n, hn]
  · apply sub_eq_zero.mp
    have hid : (2 : ℝ) • P.root α - ((m : ℝ) • P.root u + (n : ℝ) • P.root v) = z := by
      dsimp only [z]
      module
    exact hid.trans hz

end Langlands.RootData
