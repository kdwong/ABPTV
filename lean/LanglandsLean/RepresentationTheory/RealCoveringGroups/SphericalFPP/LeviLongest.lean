import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReducedWords
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Fintype.Lattice

/-! # The longest element of the complementary Levi Weyl group

For a dominant weight ξ the stabilizer of ξ is its standard Levi Weyl group.
Maximizing the inversion count in that stabilizer gives an element inverting
exactly the positive roots on whose coroots ξ vanishes. No classification of
the root system or separate construction of a Levi root pairing is required.
These assertions belong to task 11 in the fixed proof inventory.
-/

noncomputable section

open RootPairing TauCeti Set

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

/-- Dominance gives nonnegative values on every positive coroot. -/
theorem nonneg_coroot_pairing_of_positive
    (ξ : X) (hdom : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j))
    {i : ι} (hi : b.IsPos i) : 0 ≤ P.toLinearMap ξ (P.coroot i) := by
  obtain ⟨c, hc⟩ := exists_positive_coroot_coefficients P b hi
  rw [hc, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [map_nsmul]
    exact nsmul_nonneg (hdom j) _

/-- A strictly positive dominant coroot pairing detects the positive sign
of the root, even when some other simple pairings vanish. -/
theorem isPos_of_positive_dominant_coroot_pairing
    (ξ : X) (hdom : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j))
    (i : ι) (hi : 0 < P.toLinearMap ξ (P.coroot i)) : b.IsPos i := by
  let := P.indexNeg
  by_contra hn
  have hneg : b.IsPos (-i) := (RootPairing.Base.IsPos.neg_iff_not b i).mpr hn
  have he := nonneg_coroot_pairing_of_positive P b ξ hdom hneg
  rw [show P.coroot (-i) = -P.coroot i from
    (P.coroot_reflectionPerm i i).trans (P.coreflection_apply_self i), map_neg] at he
  linarith

/-- A stabilizing Weyl element preserves all coroot evaluations. -/
theorem coroot_pairing_eq_of_stabilizer
    (ξ : X) (w : P.weylGroup) (hw : w ∈ MulAction.stabilizer P.weylGroup ξ)
    (i : ι) : P.toLinearMap ξ (P.coroot (P.weylGroupToPerm w i)) =
      P.toLinearMap ξ (P.coroot i) := by
  have h := P.coroot'_weylGroupToPerm_smul w i ξ
  rw [MulAction.mem_stabilizer_iff.mp hw] at h
  exact h

/-- The reflection in a zero coroot pairing belongs to the stabilizer. -/
theorem reflection_mem_stabilizer_of_coroot_pairing_zero
    (ξ : X) (i : ι) (hi : P.toLinearMap ξ (P.coroot i) = 0) :
    RootPairing.weylGroup.ofIdx P i ∈ MulAction.stabilizer P.weylGroup ξ := by
  apply MulAction.mem_stabilizer_iff.mpr
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    P.reflection_apply]
  change ξ - P.toLinearMap ξ (P.coroot i) • P.root i = ξ
  rw [hi, zero_smul, sub_zero]

/-- Reflecting on the right in a positive root with positive image
strictly increases the inversion count. The root need not be simple. -/
theorem inversion_count_lt_mul_reflection_of_positive
    (w : P.weylGroup) (i : ι) (hi : b.IsPos i)
    (hwi : b.IsPos (P.weylGroupToPerm w i)) :
    (inversions P b w).ncard <
      (inversions P b (w * RootPairing.weylGroup.ofIdx P i)).ncard := by
  let := P.indexNeg
  let v := w * RootPairing.weylGroup.ofIdx P i
  have hv : ¬ b.IsPos (P.weylGroupToPerm v i) := by
    dsimp only [v]
    rw [P.weylGroupToPerm_mul_ofIdx_apply, ← RootPairing.indexNeg_neg,
      P.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not]
    exact not_not.mpr hwi
  obtain ⟨l, hl, hlen⟩ := exists_word_length_eq_inversion_count P b v
  obtain ⟨j, hj, he⟩ := exists_wordProd_eraseIdx_eq_mul_ofIdx P b hi l (by rwa [hl])
  have hew : wordProd P b (l.eraseIdx j) = w := by
    calc
      wordProd P b (l.eraseIdx j) = v * RootPairing.weylGroup.ofIdx P i := by rwa [hl] at he
      _ = w := by dsimp only [v]; rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
  have hbound := inversion_count_le_word_length P b (l.eraseIdx j)
  rw [hew] at hbound
  have hdel := List.length_eraseIdx_add_one hj
  rw [hlen] at hdel
  change (inversions P b w).ncard < (inversions P b v).ncard
  omega

/-- A longest element of the dominant weight stabilizer reverses exactly
its positive Levi roots. Its existence is uniform over all finite types. -/
theorem exists_longest_levi_weyl_element
    (ξ : X) (hdom : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j)) :
    ∃ w : P.weylGroup, w ∈ MulAction.stabilizer P.weylGroup ξ ∧
      (∀ v ∈ MulAction.stabilizer P.weylGroup ξ,
        (inversions P b v).ncard ≤ (inversions P b w).ncard) ∧
      ∀ i, b.IsPos i →
        (¬ b.IsPos (P.weylGroupToPerm w i) ↔ P.toLinearMap ξ (P.coroot i) = 0) := by
  classical
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let H := MulAction.stabilizer P.weylGroup ξ
  obtain ⟨u, hu⟩ := Finite.exists_max (fun u : H ↦ (inversions P b u.val).ncard)
  refine ⟨u.val, u.property, ?_, ?_⟩
  · intro v hv
    exact hu ⟨v, hv⟩
  · intro i hi
    constructor
    · intro hneg
      have hnonneg := nonneg_coroot_pairing_of_positive P b ξ hdom hi
      by_contra hz
      have hpos : 0 < P.toLinearMap ξ (P.coroot i) := lt_of_le_of_ne hnonneg (Ne.symm hz)
      apply hneg
      apply isPos_of_positive_dominant_coroot_pairing P b ξ hdom
      rw [coroot_pairing_eq_of_stabilizer P ξ u.val u.property]
      exact hpos
    · intro hz
      by_contra hpos
      have hr := reflection_mem_stabilizer_of_coroot_pairing_zero P ξ i hz
      have hm : u.val * RootPairing.weylGroup.ofIdx P i ∈ H := H.mul_mem u.property hr
      have hlt := inversion_count_lt_mul_reflection_of_positive P b u.val i hi hpos
      have hle := hu ⟨u.val * RootPairing.weylGroup.ofIdx P i, hm⟩
      exact (not_lt_of_ge hle) hlt

/-- An element fixing a dominant weight and reversing exactly its zero
positive roots is an involution. -/
theorem longest_levi_square_eq_one
    (ξ : X) (hdom : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j))
    (w : P.weylGroup) (hw : w ∈ MulAction.stabilizer P.weylGroup ξ)
    (hflip : ∀ i, b.IsPos i →
      (¬ b.IsPos (P.weylGroupToPerm w i) ↔ P.toLinearMap ξ (P.coroot i) = 0)) :
    w * w = 1 := by
  let := P.indexNeg
  apply TauCeti.eq_one_of_mapsTo_posRoots (P := P) (b := b)
  intro i hi
  change b.IsPos (P.weylGroupToPerm w (P.weylGroupToPerm w i))
  by_cases hz : P.toLinearMap ξ (P.coroot i) = 0
  · have hn := (hflip i hi).mpr hz
    have hp : b.IsPos (-(P.weylGroupToPerm w i)) :=
      (RootPairing.Base.IsPos.neg_iff_not b _).mpr hn
    have hz' : P.toLinearMap ξ (P.coroot (-(P.weylGroupToPerm w i))) = 0 := by
      rw [show P.coroot (-(P.weylGroupToPerm w i)) =
        -P.coroot (P.weylGroupToPerm w i) from
          (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _), map_neg,
        coroot_pairing_eq_of_stabilizer P ξ w hw, hz, neg_zero]
    have h := (hflip _ hp).mpr hz'
    rw [P.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not] at h
    exact not_not.mp h
  · have hp : b.IsPos (P.weylGroupToPerm w i) :=
      not_not.mp fun hn ↦ hz ((hflip i hi).mp hn)
    apply isPos_of_positive_dominant_coroot_pairing P b ξ hdom
    rw [coroot_pairing_eq_of_stabilizer P ξ w hw,
      coroot_pairing_eq_of_stabilizer P ξ w hw]
    exact lt_of_le_of_ne (nonneg_coroot_pairing_of_positive P b ξ hdom hi) (Ne.symm hz)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_longest_levi_weyl_element
