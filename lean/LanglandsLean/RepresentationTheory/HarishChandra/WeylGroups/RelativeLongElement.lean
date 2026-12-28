import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.LeviWords

/-! # The relative longest element for a dominant parameter -/

noncomputable section

open RootPairing TauCeti Set

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

/-- The long element with respect to the Levi fixing the dominant
parameter inverts exactly its strictly positive roots.

Blueprint: unitary_shimura.relative_long_element
-/
theorem relative_long_element (ξ : X) (hd : ∀ j : b.support, 0 ≤ P.toLinearMap ξ (P.coroot j)) :
    ∃ g l : P.weylGroup,
      (∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm g i)) ∧
      l ∈ MulAction.stabilizer P.weylGroup ξ ∧
      (∀ v ∈ MulAction.stabilizer P.weylGroup ξ,
        (inversions P b v).ncard ≤ (inversions P b l).ncard) ∧
      (∀ i, i ∈ inversions P b (g*l) ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i)) ∧
      (inversions P b (g*l)).ncard + (inversions P b l).ncard = (inversions P b g).ncard := by
  obtain ⟨g,hg⟩ := exists_chamber_reversing_weyl_element P b
  obtain ⟨l,hl,hm,hf⟩ := exists_longest_levi_weyl_element P b ξ hd
  have hi : l⁻¹ = l := inv_eq_of_mul_eq_one_right (longest_levi_square_eq_one P b ξ hd l hl hf)
  have he := longest_factorization_length_additive P b g hg l
  rw [hi] at he
  refine ⟨g,l,hg,hl,hm,fun i ↦ ?_,he⟩
  rw [mem_inversions, map_mul, Equiv.Perm.mul_apply, chamber_reversing_isPos_iff_not P b g hg,
    not_not]
  refine and_congr_right fun h ↦ ?_
  have hp := nonneg_coroot_pairing_of_positive P b ξ hd h
  refine not_iff_not.mp ?_
  rw [hf i h,not_lt]
  exact ⟨fun e ↦ e.le,fun h' ↦ le_antisymm h' hp⟩

end Langlands.RealCoveringGroups
