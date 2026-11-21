import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimir

/-! # The positive root sum in two ordered blocks -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

private theorem sum_typeAMatrixPositiveRoots_apply {J : Type*} [Fintype J] [LinearOrder J]
    (H : J → ℝ) :
    (∑ α ∈ typeAMatrixPositiveRoots J, α) H =
      ∑ i : J, ∑ j : J, if i < j then H i - H j else 0 := by
  let f (p : J × J) := H p.1 - H p.2
  have hs := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (J × J))) f
    (p := fun p : J × J ↦ p.1 < p.2)
  rw [Finset.subtype_univ, Finset.sum_filter, Fintype.sum_prod_type] at hs
  unfold typeAMatrixPositiveRoots
  rw [Finset.sum_map, LinearMap.sum_apply]
  exact hs

/-- The cross-block positive roots contribute the two block sums with
the complementary cardinality coefficients.

Blueprint: unitary_shimura.type_a_two_block_root_normalization
-/
theorem typeAMatrixPositiveRoots_sum_twoBlocks
    {J A D : Type*} [Fintype J] [LinearOrder J] [Fintype A] [LinearOrder A]
    [Fintype D] [LinearOrder D]
    (e : J ≃ A ⊕ D) (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d)))
    (hsep : ∀ a d, e.symm (.inl a) < e.symm (.inr d)) (H : J → ℝ) :
    let HA : A → ℝ := fun a ↦ H (e.symm (.inl a))
    let HD : D → ℝ := fun d ↦ H (e.symm (.inr d))
    (∑ α ∈ typeAMatrixPositiveRoots J, α) H =
      (∑ α ∈ typeAMatrixPositiveRoots A, α) HA +
      (∑ α ∈ typeAMatrixPositiveRoots D, α) HD +
      (Fintype.card D : ℝ) * (∑ a : A, HA a) -
      (Fintype.card A : ℝ) * (∑ d : D, HD d) := by
  intro HA HD
  let f (i j : J) := if i < j then H i - H j else 0
  have hs : (∑ i : J, ∑ j : J, f i j) =
      ∑ i : A ⊕ D, ∑ j : A ⊕ D, f (e.symm i) (e.symm j) := by
    calc
      _ = ∑ i : A ⊕ D, ∑ j : J, f (e.symm i) j := (Equiv.sum_comp e.symm _).symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (Equiv.sum_comp e.symm _).symm
  have hrev (a : A) (d : D) : ¬ (e.symm (.inr d) < e.symm (.inl a)) :=
    (hsep a d).asymm
  have hcross : (∑ a : A, ∑ d : D, (HA a - HD d)) =
      (Fintype.card D : ℝ) * (∑ a : A, HA a) -
      (Fintype.card A : ℝ) * (∑ d : D, HD d) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.mul_sum]
  simp only [sum_typeAMatrixPositiveRoots_apply]
  change (∑ i : J, ∑ j : J, f i j) = _
  rw [hs]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, f, hA.lt_iff_lt, hD.lt_iff_lt,
    hsep, hrev, if_true, if_false, Finset.sum_const_zero]
  change
    (∑ i : A, ∑ j : A, if i < j then HA i - HA j else 0) + 0 +
    ((∑ a : A, ∑ d : D, (HA a - HD d)) +
      (∑ i : D, ∑ j : D, if i < j then HD i - HD j else 0)) = _
  rw [hcross]
  abel

end Langlands.RealCoveringGroups
