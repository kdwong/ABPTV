import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Chamber reversal and opposition for every finite root system

The longest element is obtained by maximizing the number of inversions.
The argument constructs its opposition permutation without a classification
of Dynkin diagrams. These are constituents of task 11 in the fixed inventory.
-/

noncomputable section

open RootPairing TauCeti Set

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

omit [P.IsRootSystem] [P.IsReduced] in
/-- Sending every simple root to a negative root sends every positive
root to a negative root. -/
theorem weyl_sends_positive_to_negative_of_simple
    (w : P.weylGroup)
    (hsimple : ∀ i ∈ b.support, ¬ b.IsPos (P.weylGroupToPerm w i)) :
    ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i) := by
  intro i hi
  apply hi.induction_on_add hsimple
  intro j k l hroot hj hk
  exact add_mem_negRoots P b hj (hsimple k hk) (P.root_weylGroupToPerm_eq_add w hroot)

/-- Every finite root system has a Weyl element reversing its positive
chamber. No assumption that minus one belongs to the Weyl group is used. -/
theorem exists_chamber_reversing_weyl_element :
    ∃ w : P.weylGroup, ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i) := by
  classical
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  obtain ⟨w, hw⟩ := Finite.exists_max (fun w : P.weylGroup ↦ (inversions P b w).ncard)
  refine ⟨w, weyl_sends_positive_to_negative_of_simple P b w ?_⟩
  intro i hi
  by_contra hpos
  have hnot : i ∉ inversions P b w := fun h ↦ h.2 hpos
  have hinc := ncard_inversions_mul_ofIdx_of_notMem P w b hi hnot
  have hle := hw (w * RootPairing.weylGroup.ofIdx P i)
  omega

omit [P.IsRootSystem] in
/-- Every chamber-reversing Weyl element is an involution. -/
theorem chamber_reversing_weyl_square_eq_one
    (w : P.weylGroup)
    (hw : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i)) : w * w = 1 := by
  let := P.indexNeg
  apply TauCeti.eq_one_of_mapsTo_posRoots (P := P) (b := b)
  intro i hi
  have hwi := hw i hi
  have hneg : b.IsPos (-(P.weylGroupToPerm w i)) :=
    by simpa only [RootPairing.Base.IsPos.neg_iff_not] using hwi
  have h := hw (-(P.weylGroupToPerm w i)) hneg
  rw [P.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not] at h
  have hpos : b.IsPos (P.weylGroupToPerm w (P.weylGroupToPerm w i)) := by tauto
  simpa only [map_mul, Equiv.Perm.mul_apply, mem_posRoots] using hpos

/-- Negation after the longest Weyl element permutes the simple roots. -/
theorem chamber_reversing_preserves_simple_after_neg
    (w : P.weylGroup)
    (hw : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i)) :
    letI := P.indexNeg
    ∀ i ∈ b.support, -(P.weylGroupToPerm w i) ∈ b.support := by
  let := P.indexNeg
  let q : ι → ι := fun i ↦ -(P.weylGroupToPerm w i)
  have hqpos (i : ι) (hi : b.IsPos i) : b.IsPos (q i) := by
    simpa only [q, RootPairing.Base.IsPos.neg_iff_not] using hw i hi
  have hw2 := chamber_reversing_weyl_square_eq_one P b w hw
  have hqq (i : ι) : q (q i) = i := by
    change -(P.weylGroupToPerm w (-(P.weylGroupToPerm w i))) = i
    rw [P.weylGroupToPerm_neg, neg_neg]
    have h := congrArg (fun u : P.weylGroup ↦ P.weylGroupToPerm u i) hw2
    simpa only [map_mul, Equiv.Perm.mul_apply, map_one, Equiv.Perm.one_apply] using h
  have hroot (i : ι) : P.root (q i) = -(w • P.root i) := by
    dsimp only [q]
    rw [P.root_neg_index, P.weylGroup_apply_root]
  intro i hi
  by_contra hnot
  obtain ⟨j, hj, k, hk, he⟩ := exists_isPos_root_eq_add_of_notMem_support
    (hqpos i (b.isPos_of_mem_support hi)) hnot
  have hsum : P.root (q (q i)) = P.root (q k) + P.root (q j) := by
    calc
      P.root (q (q i)) = -(w • P.root (q i)) := hroot (q i)
      _ = -(w • (P.root k + P.root j)) := congrArg (fun x : X ↦ -(w • x)) he
      _ = P.root (q k) + P.root (q j) := by
        rw [smul_add, neg_add, ← hroot k, ← hroot j]
  rw [hqq] at hsum
  exact root_ne_add_of_mem_support hi (hqpos k hk)
    (hqpos j (b.isPos_of_mem_support hj)) hsum

/-- The opposition permutation is constructed on the actual simple-root
index set; it is an involution and equals minus the longest element there. -/
theorem exists_opposition_permutation
    (w : P.weylGroup)
    (hw : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i)) :
    letI := P.indexNeg
    ∃ op : Equiv.Perm b.support, Function.Involutive op ∧
      ∀ i : b.support, (op i : ι) = -(P.weylGroupToPerm w i) := by
  let := P.indexNeg
  have hw2 := chamber_reversing_weyl_square_eq_one P b w hw
  let q : b.support → b.support := fun i ↦
    ⟨-(P.weylGroupToPerm w i), chamber_reversing_preserves_simple_after_neg P b w hw i i.property⟩
  have hqq : Function.Involutive q := by
    intro i
    apply Subtype.ext
    change -(P.weylGroupToPerm w (-(P.weylGroupToPerm w i))) = (i : ι)
    rw [P.weylGroupToPerm_neg, neg_neg]
    have h := congrArg (fun u : P.weylGroup ↦ P.weylGroupToPerm u i) hw2
    simpa only [map_mul, Equiv.Perm.mul_apply, map_one, Equiv.Perm.one_apply] using h
  exact ⟨⟨q, q, hqq, hqq⟩, hqq, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_chamber_reversing_weyl_element
#print axioms Langlands.RealCoveringGroups.exists_opposition_permutation
