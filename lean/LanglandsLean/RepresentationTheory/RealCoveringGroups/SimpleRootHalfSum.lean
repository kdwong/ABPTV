import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootBaseRegularDirection
import Mathlib.Tactic

/-!
# The exact simple-root half-sum and positive-root shifts

The original finite positive-root set with the selected simple root
removed is preserved by its actual reflection permutation. Summing gives
the exact half-sum reflection formula and its coroot value. The existing
base height and reducedness give positivity of the adjacent root shifts.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped Classical

namespace Langlands.RealCoveringGroups

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The actual simple reflection sends the half-sum of the actual
positive roots to that half-sum minus its selected simple root.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem simple_reflection_halfSum (i : ι) (hi : i ∈ b.support) :
    P.reflection i ((1 / 2 : ℝ) • ∑ j ∈ Finset.univ.filter b.IsPos, P.root j) =
      (1 / 2 : ℝ) • (∑ j ∈ Finset.univ.filter b.IsPos, P.root j) - P.root i := by
  classical
  let S := Finset.univ.filter b.IsPos
  let U := S.erase i
  have his : i ∈ S := by simpa [S] using b.isPos_of_mem_support hi
  have hnegative : ¬ b.IsPos (P.reflectionPerm i i) := by
    letI := P.indexNeg
    change ¬ 0 < b.height (-i)
    rw [b.height_reflectionPerm_self, b.height_one_of_mem_support hi]
    norm_num
  have hmaps (j : ι) (hj : j ∈ U) : P.reflectionPerm i j ∈ U := by
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    have hjpos : b.IsPos j := (Finset.mem_filter.mp hjS).2
    have hpos : b.IsPos (P.reflectionPerm i j) := hjpos.reflectionPerm hi hji
    have hne : P.reflectionPerm i j ≠ i := by
      intro h
      have he : j = P.reflectionPerm i i :=
        (P.reflectionPerm_self i j).symm.trans (congrArg (P.reflectionPerm i) h)
      exact hnegative (he ▸ hjpos)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
  have himage : U.image (P.reflectionPerm i) = U := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact hmaps k hk
    · intro hj
      exact Finset.mem_image.mpr ⟨P.reflectionPerm i j, hmaps j hj,
        P.reflectionPerm_self i j⟩
  have hsum : ∑ j ∈ U, P.reflection i (P.root j) = ∑ j ∈ U, P.root j := by
    calc
      _ = ∑ j ∈ U, P.root (P.reflectionPerm i j) := by
        simp only [P.root_reflectionPerm]
      _ = ∑ j ∈ U.image (P.reflectionPerm i), P.root j :=
        (Finset.sum_image (P.reflectionPerm i).injective.injOn).symm
      _ = _ := by rw [himage]
  have hsplit : (∑ j ∈ S, P.root j) = P.root i + ∑ j ∈ U, P.root j := by
    have hS : S = insert i U := (Finset.insert_erase his).symm
    rw [hS, Finset.sum_insert (by simp [U])]
  change P.reflection i ((1 / 2 : ℝ) • ∑ j ∈ S, P.root j) =
    (1 / 2 : ℝ) • (∑ j ∈ S, P.root j) - P.root i
  rw [map_smul, hsplit, map_add, P.reflection_apply_self, map_sum, hsum]
  module

set_option backward.isDefEq.respectTransparency false in
/-- The actual simple coroot evaluates the actual half-sum to one.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem simple_coroot_halfSum (i : ι) (hi : i ∈ b.support) :
    P.coroot' i ((1 / 2 : ℝ) • ∑ j ∈ Finset.univ.filter b.IsPos, P.root j) = 1 := by
  let ρ := (1 / 2 : ℝ) • ∑ j ∈ Finset.univ.filter b.IsPos, P.root j
  have h : P.reflection i ρ = ρ - P.root i := simple_reflection_halfSum P b i hi
  rw [P.reflection_apply] at h
  have hs : P.coroot' i ρ • P.root i = (1 : ℝ) • P.root i := by
    rw [one_smul]
    exact sub_right_inj.mp h
  exact smul_left_injective ℝ (P.ne_zero i) hs

set_option backward.isDefEq.respectTransparency false in
/-- Adding the selected simple root to another positive root, when the
result is a root, gives another positive root distinct from that simple root.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_root_add_simple_other (i j k : ι) (hi : i ∈ b.support)
    (hj : b.IsPos j) (hji : j ≠ i) (hk : P.root k = P.root j + P.root i) :
    b.IsPos k ∧ k ≠ i := by
  refine ⟨hj.add (b.isPos_of_mem_support hi) hk, ?_⟩
  intro hki
  subst k
  have hz : P.root j = 0 := add_right_cancel (hk.symm.trans (zero_add _).symm)
  exact P.ne_zero j hz

set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the selected simple root from another positive root,
when the result is a root, gives another positive root distinct from that
simple root. The excluded double root is ruled out by the actual base theorem.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positive_root_sub_simple_other (i j k : ι) (hi : i ∈ b.support)
    (hj : b.IsPos j) (hji : j ≠ i) (hk : P.root k = P.root j - P.root i) :
    b.IsPos k ∧ k ≠ i := by
  refine ⟨hj.sub hi hk, ?_⟩
  intro hki
  subst k
  have htwo : P.root j = (2 : ℝ) • P.root i := by
    simpa only [two_smul] using (eq_sub_iff_add_eq.mp hk).symm
  have hm : (2 : ℝ) • P.root i ∈ Set.range P.root := ⟨j, htwo⟩
  letI : IsAddTorsionFree M := .of_isTorsionFree ℝ M
  letI : IsAddTorsionFree N := .of_isTorsionFree ℝ N
  rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem i hi (2 : ℝ) hm with h | h
  · norm_num at h
  · norm_num at h

end Langlands.RealCoveringGroups
