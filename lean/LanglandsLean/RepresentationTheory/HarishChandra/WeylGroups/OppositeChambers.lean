import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers

/-! # The relative longest Weyl element and opposite chambers -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}
  {Q : RelativeChamber P J ξ}

omit [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] in
/-- The identity yields the initial chamber.

Blueprint: unitary_shimura.opposite_chambers
-/
theorem weyl_initial (h : IsWeylChamber P J ξ b 1 Q) : Q.val = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  obtain ⟨i,hi,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
  have hn := (h.2 i hi t he).mp ht
  simp at hn

/-- Inverting all the roots outside the Levi yields the opposite chamber.

Blueprint: unitary_shimura.opposite_chambers
-/
theorem weyl_opposite (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    {w : P.weylGroup} (h : IsWeylChamber P J ξ b w Q)
    (hi : ∀ i, i ∈ inversions P b w ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i)) :
    Q.val = Finset.univ := by
  refine Finset.eq_univ_of_forall fun t ↦ ?_
  obtain ⟨i,hp,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
  exact (h.2 i hp t he).mpr ((hi i).mpr
    ⟨isPos_of_positive_dominant_coroot_pairing P b ξ (fun j ↦ hξ.simple j j.property) i hp,hp⟩)

/-- The longest relative element transports the Levi to a standard Levi.

Blueprint: unitary_shimura.opposite_chambers
-/
theorem long_admissible (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ)) :
    ∃ g l : P.weylGroup,
      (∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm g i)) ∧
      l ∈ MulAction.stabilizer P.weylGroup ξ ∧
      (∀ v ∈ MulAction.stabilizer P.weylGroup ξ,
        (inversions P b v).ncard ≤ (inversions P b l).ncard) ∧
      (∀ i, i ∈ inversions P b (g*l) ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i)) ∧
      ∀ i ∈ J, P.weylGroupToPerm (g*l) i ∈ b.support := by
  obtain ⟨g,h,hg,hh,hm,hi,_⟩ := relative_long_element P b ξ (fun j ↦ hξ.simple j j.property)
  obtain ⟨w,hd,hw⟩ := shortest_dominant P b (-ξ)
  have he : g*h = w := by
    apply weyl_eq_of_signs P b
    intro i ip
    apply not_iff_not.mp
    have he := hi i
    rw [mem_inversions,and_iff_right ip,and_iff_right ip] at he
    rw [hw i ip,map_neg,LinearMap.neg_apply,neg_lt_zero]
    exact he
  refine ⟨g,h,hg,hh,hm,hi,fun i hj ↦ ?_⟩
  rw [he]
  exact transports_simple_zero P b _ w hd hw (hξ.1 hj) (by
    rw [map_neg,LinearMap.neg_apply,hξ.2.1 i hj,neg_zero])

end Langlands.RealCoveringGroups.StandardIntegral
