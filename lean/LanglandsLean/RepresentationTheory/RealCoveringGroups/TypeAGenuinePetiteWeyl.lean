import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylComparison

/-! # The two-row Weyl factors in the genuine type A calculation -/

noncomputable section

open Set Equiv RootPairing

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem swap_fixes_subset_of_same_membership (k : ℕ) (S : powersetCard J k)
    (i j : J) (h : i ∈ S.val ↔ j ∈ S.val) :
    powersetCard.map k (Equiv.swap i j).toEmbedding S = S := by
  apply Subtype.ext
  ext a
  rw [powersetCard.val_map, Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hi : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    exact h.symm
  by_cases hj : a = j
  · subst a
    rw [Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The sign of the symmetric group on three coordinates is absent from
every permutation representation on subsets. Two of the three
coordinates have equal membership in any fixed subset. -/
theorem unsignedSubsetRepresentation_excludesTripleSign (k : ℕ) :
    ExcludesTripleSign (unsignedSubsetRepresentation (ι := J) k) := by
  classical
  intro a b c hab hac hbc v hv hw
  let ρ := unsignedSubsetRepresentation (ι := J) k
  have hbcv : ρ (swap b c) v = -v := by
    have he := swap_mul_swap_mul_swap (x := b) (y := a) (z := c) hab.symm hbc
    rw [swap_comm b a, swap_comm c b] at he
    rw [← he, map_mul, map_mul]
    simp only [Module.End.mul_apply, ρ, hv, hw, map_neg, neg_neg]
  funext S
  have hzero (i j : J) (h : i ∈ S.val ↔ j ∈ S.val) (he : ρ (swap i j) v = -v) : v S = 0 := by
    have hS := congrFun he S
    change v (powersetCard.map k (Equiv.swap i j).symm.toEmbedding S) = -(v S) at hS
    rw [Equiv.symm_swap, swap_fixes_subset_of_same_membership k S i j h] at hS
    linear_combination hS / 2
  have hm : (a ∈ S.val ↔ b ∈ S.val) ∨ (a ∈ S.val ↔ c ∈ S.val) ∨
      (b ∈ S.val ↔ c ∈ S.val) := by
    by_cases ha : a ∈ S.val <;> by_cases hb : b ∈ S.val <;> by_cases hc : c ∈ S.val <;>
      simp [ha, hb, hc]
  rcases hm with hm | hm | hm
  · exact hzero a b hm hv
  · exact hzero a c hm hw
  · exact hzero b c hm hbcv

/-- The two-row deletion representation inherits the same sign
exclusion from the subset permutation representation. -/
theorem twoRowDeletionKernel_excludesTripleSign (k : ℕ) :
    ExcludesTripleSign (twoRowDeletionKernel (ι := J) k).toRepresentation := by
  intro a b c hab hac hbc v hv hw
  apply Subtype.ext
  exact unsignedSubsetRepresentation_excludesTripleSign (k + 1) hab hac hbc
    (congrArg Subtype.val hv) (congrArg Subtype.val hw)

variable {ι M N V : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℂ V]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- In a type $A$ Weyl identification, the exclusion of the three-coordinate
sign gives the petite condition. The required adjacent transpositions
share their first coordinate. -/
theorem isPetiteWeylRepresentation_of_excludesTripleSign
    (b : P.Base) (u : Perm J ≃* P.weylGroup) (hG₂ : IsEmpty P.EmbeddedG2)
    (hpair : ∀ i ∈ b.support, ∀ j ∈ b.support, AreAdjacentRoots P i j →
      ∃ (a c d : J), a ≠ c ∧ a ≠ d ∧ c ≠ d ∧
        u (swap a c) = weylGroup.ofIdx P i ∧ u (swap a d) = weylGroup.ofIdx P j)
    (ρ : Representation ℂ (Perm J) V) (hρ : ExcludesTripleSign ρ) :
    IsPetiteWeylRepresentation P b (ρ.comp u.symm.toMonoidHom) := by
  constructor
  · intro i hi j hj hAdj hsign
    obtain ⟨a, c, d, hac, had, hcd, hi', hj'⟩ := hpair i hi j hj hAdj
    obtain ⟨v, hv, hvi, hvj⟩ := (containsRootPairSign_iff_exists_negative_eigenvector
      P (ρ.comp u.symm.toMonoidHom) i j).mp hsign
    apply hv
    apply hρ hac had hcd
    · rw [← hi'] at hvi
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, u.symm_apply_apply] using hvi
    · rw [← hj'] at hvj
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, u.symm_apply_apply] using hvj
  · exact fun S ↦ (hG₂.false S).elim

end Langlands.RealCoveringGroups
