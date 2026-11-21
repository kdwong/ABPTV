import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants

/-! # Exterior degrees and diagonal signs in type B -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The two exterior degrees of a coordinate wedge tensor with trivial
determinant-one diagonal sign character are equal if the additional
coordinate is omitted and the subsets agree. If the subsets agree and
the additional coordinate is included, the first degree exceeds the
second by one. Complementary subsets require omission of the additional
coordinate and a sum of degrees equal to the common number of coordinates.

Blueprint: unitary_shimura.type_b_exterior_degrees
-/
theorem typeB_exteriorDegrees_of_trivial_sign_character
    (S : Finset (Option J)) (T : Finset J)
    (hS : 2 * S.card ≤ Fintype.card J + 1)
    (hT : 2 * T.card ≤ Fintype.card J) :
    let R := Finset.univ.filter fun j ↦ some j ∈ S
    (∀ d : J → ℤˣ, (∏ i, d i) = 1 → (∏ i ∈ R, d i) * (∏ i ∈ T, d i) = 1) →
    (R = T ∧ S.card = T.card + if none ∈ S then 1 else 0) ∨
      (T = Rᶜ ∧ none ∉ S ∧ S.card = (Fintype.card J + 1) / 2 ∧
        T.card = Fintype.card J / 2) := by
  classical
  intro R hfix
  let e : J ↪ Option J := ⟨some, Option.some_injective J⟩
  have he : R.map e = S.erase none := by
    ext x
    cases x with
    | none =>
      simp only [Finset.mem_map, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      rintro ⟨j, _, h⟩
      change some j = none at h
      cases h
    | some j =>
      simp [e, R]
  have hc : R.card = (S.erase none).card := by
    rw [← he, Finset.card_map]
  have hcard : S.card = R.card + if none ∈ S then 1 else 0 := by
    by_cases hs : none ∈ S
    · rw [if_pos hs, hc, Finset.card_erase_add_one hs]
    · rw [if_neg hs, hc, Finset.erase_eq_of_notMem hs, add_zero]
  rcases (prod_even_signs_mul_prod_eq_one_iff R T).mp hfix with h | h
  · exact Or.inl ⟨h, by rwa [h] at hcard⟩
  · have hsum := Finset.card_compl_add_card R
    rw [← h] at hsum
    have hno : none ∉ S := by
      intro hs
      rw [if_pos hs] at hcard
      omega
    rw [if_neg hno, add_zero] at hcard
    exact Or.inr ⟨h, hno, by omega, by omega⟩

end Langlands.RealCoveringGroups
