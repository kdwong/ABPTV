import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPermutationGenerators

/-!
# Generators of the even signed permutation group

Home node: `unitary_shimura.classical_signed_weyl_groups`.

The permutations and double sign changes generate the even subgroup.
Fix one coordinate. Each sign vector of total sign one is the product
of the double changes at each negative coordinate and the fixed coordinate.
-/

noncomputable section

open scoped BigOperators Classical

namespace Langlands.RealCoveringGroups

variable {I : Type*} [Fintype I]

/-- The complex total sign is one exactly when the product of the integer
units is one.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem totalCoordinateSign_eq_one_iff_prod (g : SignedPermutation I) :
    totalCoordinateSign g = 1 ↔ (∏ i, g.left i) = 1 := by
  have h : totalCoordinateSign g = (((∏ i, g.left i : ℤˣ) : ℤ) : ℂ) := by
    change (∏ i, ((g.left i : ℤ) : ℂ)) = _
    rw [Units.coe_prod, Int.cast_prod]
  rw [h]
  constructor
  · intro he
    exact Units.ext (Int.cast_injective (by simpa only [Units.val_one, Int.cast_one] using he))
  · intro he
    rw [he, Units.val_one, Int.cast_one]

/-- Any subgroup containing the pure swaps and the double sign changes
contains the even signed permutation group.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem evenSignedPermutation_le_of_swaps_doubleFlips [Nonempty I]
    (H : Subgroup (SignedPermutation I))
    (hs : ∀ i j : I, SemidirectProduct.inr (Equiv.swap i j) ∈ H)
    (hf : ∀ i j : I, SemidirectProduct.inl
      (Pi.mulSingle i (-1 : ℤˣ) * Pi.mulSingle j (-1 : ℤˣ)) ∈ H) :
    evenSignedPermutation ≤ H := by
  let r : Equiv.Perm I →* SignedPermutation I := SemidirectProduct.inr
  let l : (I → ℤˣ) →* SignedPermutation I := SemidirectProduct.inl
  have hr (p : Equiv.Perm I) : r p ∈ H := by
    induction p using Equiv.Perm.swap_induction_on with
    | one =>
      rw [map_one]
      exact H.one_mem
    | swap_mul p i j _ hp =>
      rw [map_mul]
      exact H.mul_mem (hs i j) hp
  let i₀ : I := Classical.arbitrary I
  let m : ℤˣ →* I → ℤˣ := MonoidHom.mulSingle (fun _ : I ↦ ℤˣ) i₀
  have hl (ε : I → ℤˣ) (hε : (∏ i, ε i) = 1) : l ε ∈ H := by
    have hprod : (∏ i, Pi.mulSingle i (ε i) * m (ε i)) = ε := by
      rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle, ← map_prod, hε, map_one, mul_one]
    change ε ∈ H.comap l
    rw [← hprod]
    apply (H.comap l).prod_mem
    intro i _
    change l (Pi.mulSingle i (ε i) * Pi.mulSingle i₀ (ε i)) ∈ H
    rcases Int.units_eq_one_or (ε i) with hi | hi
    · rw [hi, Pi.mulSingle_one, Pi.mulSingle_one, mul_one, map_one]
      exact H.one_mem
    · simpa only [hi] using hf i i₀
  intro g hg
  have he : (∏ i, g.left i) = 1 :=
    (totalCoordinateSign_eq_one_iff_prod g).mp hg
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact H.mul_mem (hl g.left he) (hr g.right)

end Langlands.RealCoveringGroups
