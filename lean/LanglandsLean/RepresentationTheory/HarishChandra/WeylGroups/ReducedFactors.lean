import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedWords
import Mathlib.Data.List.ProdSigma

/-! # The positive coroots in a reduced normalized intertwiner

For a word whose product is read from left to right, the parameter at the
leftmost factor is evaluated on the inverse image of its simple coroot
under the remaining word. The resulting roots are inversions of the word.
These assertions belong to task 11 of the fixed proof inventory.
-/

noncomputable section

open RootPairing TauCeti Set

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- The ordered simple letters and coroot indices for a word.

Blueprint: harish_chandra.weyl_parameters, unitary_shimura.spherical_fpp
-/
def reducedWeylFactors : List b.support → List (b.support × ι)
  | [] => []
  | i :: l => (i, P.weylGroupToPerm (wordProd P b l)⁻¹ i) :: reducedWeylFactors l

@[simp] theorem reducedWeylFactors_letters (l : List b.support) :
    (reducedWeylFactors P b l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [reducedWeylFactors, ih]

/-- Each tail of a reduced word is reduced, and the root appended on
the left is positive after applying the inverse of that tail. -/
theorem reduced_cons_tail_and_positive
    (i : b.support) (l : List b.support)
    (hlen : (inversions P b (wordProd P b (i :: l))).ncard = (i :: l).length) :
    (inversions P b (wordProd P b l)).ncard = l.length ∧
      b.IsPos (P.weylGroupToPerm (wordProd P b l)⁻¹ i) := by
  let v := wordProd P b l
  have hbound := inversion_count_le_word_length P b l
  have hstep := ncard_inversions_mul_ofIdx P v⁻¹ b i.property
  have hcount : (inversions P b (v⁻¹ * RootPairing.weylGroup.ofIdx P i)).ncard =
      l.length + 1 := by
    have he : v⁻¹ * RootPairing.weylGroup.ofIdx P i =
        (wordProd P b (i :: l))⁻¹ := by simp [wordProd_cons, v]
    rw [he, inversion_count_inv_eq, hlen, List.length_cons]
  rw [inversion_count_inv_eq] at hstep
  have hv : (inversions P b v).ncard = l.length := by
    change (inversions P b v).ncard ≤ l.length at hbound
    omega
  refine ⟨hv, ?_⟩
  by_contra hn
  have hi : (i : ι) ∈ inversions P b v⁻¹ := ⟨b.isPos_of_mem_support i.property, hn⟩
  have hd := ncard_inversions_mul_ofIdx_of_mem P v⁻¹ b i.property hi
  rw [inversion_count_inv_eq] at hd
  omega

/-- Left multiplication by a simple reflection with positive inverse
image preserves every inversion already present. -/
theorem inversions_subset_left_simple_ascent
    (v : P.weylGroup) (i : b.support)
    (hi : b.IsPos (P.weylGroupToPerm v⁻¹ i)) :
    inversions P b v ⊆ inversions P b (RootPairing.weylGroup.ofIdx P i * v) := by
  let := P.indexNeg
  intro j hj
  refine ⟨hj.1, ?_⟩
  rw [P.weylGroupToPerm_ofIdx_mul_apply]
  have hne : P.weylGroupToPerm v j ≠ (i : ι) := by
    intro he
    exact hj.2 (he ▸ b.isPos_of_mem_support i.property)
  have hneneg : P.weylGroupToPerm v j ≠ P.reflectionPerm i i := by
    intro he
    have hji : j = -(P.weylGroupToPerm v⁻¹ i) := by
      apply (P.weylGroupToPerm v).injective
      rw [P.weylGroupToPerm_neg, he, ← RootPairing.indexNeg_neg]
      simp only [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hjpos := hj.1
    rw [hji, RootPairing.Base.IsPos.neg_iff_not] at hjpos
    exact hjpos hi
  exact (RootPairing.Base.isPos_reflectionPerm_iff P b i.property hne hneneg).not.mpr hj.2

/-- Every coroot index appearing in a reduced word is a positive
inversion of its Weyl product. -/
theorem reducedWeylFactors_mem_inversions
    (l : List b.support)
    (hlen : (inversions P b (wordProd P b l)).ncard = l.length) :
    ∀ f ∈ reducedWeylFactors P b l, f.2 ∈ inversions P b (wordProd P b l) := by
  induction l with
  | nil => simp [reducedWeylFactors]
  | cons i l ih =>
    obtain ⟨htail, hpos⟩ := reduced_cons_tail_and_positive P b i l hlen
    intro f hf
    rw [reducedWeylFactors, List.mem_cons] at hf
    rcases hf with rfl | hf
    · refine ⟨hpos, ?_⟩
      rw [wordProd_cons, P.weylGroupToPerm_ofIdx_mul_apply]
      simp only [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact reflectionPerm_self_notMem_posRoots P b (b.isPos_of_mem_support i.property)
    · exact inversions_subset_left_simple_ascent P b (wordProd P b l) i hpos
        (ih htail f hf)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.reducedWeylFactors_mem_inversions
