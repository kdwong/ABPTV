import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.LeviLongest
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.LongestElement

/-! # Reduced expressions adapted to the complementary Levi

The reduced expression of a dominant-weight stabilizer uses only simple
reflections fixing that weight. The longest ambient element factors through
a longest stabilizer element with additive inversion counts.
These assertions belong to task 11 of the fixed proof inventory.
-/

noncomputable section

open RootPairing TauCeti Set

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

/-- A stabilizer element admits a reduced expression using only the
simple reflections on whose coroots the dominant weight vanishes. -/
theorem exists_reduced_stabilizer_word
    (ξ : X) (hdom : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j))
    (w : P.weylGroup) (hw : w ∈ MulAction.stabilizer P.weylGroup ξ) :
    ∃ l : List b.support, wordProd P b l = w ∧
      l.length = (inversions P b w).ncard ∧
      ∀ j ∈ l, P.toLinearMap ξ (P.coroot j) = 0 := by
  classical
  let := P.indexNeg
  suffices ∀ n (v : P.weylGroup), (inversions P b v).ncard = n →
      v ∈ MulAction.stabilizer P.weylGroup ξ →
      ∃ l : List b.support, wordProd P b l = v ∧ l.length = n ∧
        ∀ j ∈ l, P.toLinearMap ξ (P.coroot j) = 0 from this _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hvξ
    by_cases hv1 : v = 1
    · subst v
      exact ⟨[], by simp, by simpa using hv, by simp⟩
    obtain ⟨i, hi, hinv⟩ := exists_mem_support_mem_inversions_of_ne_one P b hv1
    have hz : P.toLinearMap ξ (P.coroot i) = 0 := by
      have hneg := (mem_inversions P b v i).mp hinv
      have hpos : b.IsPos (-(P.weylGroupToPerm v i)) :=
        (RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg.2
      have hn := nonneg_coroot_pairing_of_positive P b ξ hdom hpos
      rw [show P.coroot (-(P.weylGroupToPerm v i)) =
        -P.coroot (P.weylGroupToPerm v i) from
          (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _), map_neg,
        coroot_pairing_eq_of_stabilizer P ξ v hvξ] at hn
      exact le_antisymm (by linarith) (hdom ⟨i, hi⟩)
    let r := RootPairing.weylGroup.ofIdx P i
    have hr := reflection_mem_stabilizer_of_coroot_pairing_zero P ξ i hz
    have hcount : (inversions P b (v * r)).ncard + 1 = n :=
      (ncard_inversions_mul_ofIdx_of_mem P v b hi hinv).trans hv
    obtain ⟨l, hl, hlen, hzero⟩ := ih _ (by omega) (v * r) rfl
      ((MulAction.stabilizer P.weylGroup ξ).mul_mem hvξ hr)
    refine ⟨l ++ [⟨i, hi⟩], ?_, by simpa [hlen] using hcount, ?_⟩
    · simp only [wordProd_append, wordProd_cons, wordProd_nil, mul_one, hl, r]
      rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
    · intro j hj
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact hzero j hj
      · exact hz

/-- A chamber-reversing element exchanges the signs of all roots. -/
theorem chamber_reversing_isPos_iff_not
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i)) (i : ι) :
    b.IsPos (P.weylGroupToPerm w₀ i) ↔ ¬ b.IsPos i := by
  let := P.indexNeg
  constructor
  · exact fun h hp ↦ hw₀ i hp h
  · intro hn
    have h := hw₀ (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hn)
    rw [P.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not] at h
    exact not_not.mp h

/-- The inversions of a longest element followed by an inverse form the
complement of the inversions of that inverse among the positive roots. -/
theorem inversions_longest_mul_inv
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (v : P.weylGroup) :
    inversions P b (w₀ * v⁻¹) = posRoots P b \ inversions P b v⁻¹ := by
  ext i
  simp only [mem_inversions, mem_posRoots_sdiff_inversions, map_mul,
    Equiv.Perm.mul_apply, chamber_reversing_isPos_iff_not P b w₀ hw₀, not_not]

/-- The ambient longest element factors through every Weyl element
with additive inversion counts. In particular this applies to the longest
element of the complementary Levi. -/
theorem longest_factorization_length_additive
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (v : P.weylGroup) :
    (inversions P b (w₀ * v⁻¹)).ncard + (inversions P b v).ncard =
      (inversions P b w₀).ncard := by
  have hfull : inversions P b w₀ = posRoots P b :=
    (inversions_eq_posRoots_iff P b w₀).mpr fun i hi ↦ hw₀ i hi
  rw [inversions_longest_mul_inv P b w₀ hw₀, hfull,
    ← inversion_count_inv_eq P b v]
  exact Set.ncard_sdiff_add_ncard_of_subset (inversions_subset_posRoots P b v⁻¹)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_reduced_stabilizer_word
#print axioms Langlands.RealCoveringGroups.longest_factorization_length_additive
