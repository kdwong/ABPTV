import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants

/-! # The split diagonal directions of a compact orthogonal product

The home node is `unitary_shimura.orthogonal_product_split_diagonal`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- In the compact product of two orthogonal groups, the rectangular
block of a split diagonal direction has entries only at the paired
coordinate positions. The embedding specifies those positions.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
def orthogonalProductSplitDiagonal (e : J ↪ T) (t : J → ℝ) : Matrix T J ℝ :=
  Matrix.of fun a b ↦ if a = e b then t b else 0

omit [DecidableEq J] in
private theorem orthogonalProductSplitDiagonal_action_apply (e : J ↪ T)
    (P : Matrix T T ℝ) (Q : Matrix J J ℝ) (t : J → ℝ) (a : T) (b : J) :
    (P * orthogonalProductSplitDiagonal e t * Qᵀ) a b =
        ∑ j, (P a (e j) * t j) * Q b j := by
  have h (j : J) : (P * orthogonalProductSplitDiagonal e t) a j = P a (e j) * t j := by
    simp [Matrix.mul_apply, orthogonalProductSplitDiagonal, mul_ite]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h]

private theorem sum_mul_column_eq {T : Type*} [Fintype T] [DecidableEq T]
    (A : Matrix T T ℝ) (hA : Aᵀ * A = 1) (i j : T) :
    (∑ r, A r i * A r j) = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrArg (fun B : Matrix T T ℝ ↦ B i j) hA

private theorem sign_of_square_one (x : ℝ) (hx : x * x = 1) :
    ∃ d : ℤˣ, x = ((d : ℤ) : ℝ) := by
  have hx' : (x - 1) * (x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hx' with h | h
  · exact ⟨1, by simpa using sub_eq_zero.mp h⟩
  · exact ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h⟩

/-- Orthogonal matrices preserve the rectangular split diagonal directions
if and only if their shared columns are signed coordinate vectors for
the same permutation. This applies to both equal-dimensional factors
and factors with one additional coordinate in the first.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_preserves_splitDiagonal_iff (e : J ↪ T)
    (P : Matrix T T ℝ) (Q : Matrix J J ℝ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (∀ (t : J → ℝ) (a : T) (b : J), a ≠ e b →
        (P * orthogonalProductSplitDiagonal e t * Qᵀ) a b = 0) ↔
    ∃ (σ : Equiv.Perm J) (d c : J → ℤˣ),
      (∀ a j, P a (e j) = if a = e (σ j) then ((d j : ℤ) : ℝ) else 0) ∧
      ∀ b j, Q b j = if b = σ j then ((c j : ℤ) : ℝ) else 0 := by
  classical
  constructor
  · intro h
    have hprod (a : T) (b j : J) (hab : a ≠ e b) : P a (e j) * Q b j = 0 := by
      have ht := h (Pi.single j (1 : ℝ)) a b hab
      rw [orthogonalProductSplitDiagonal_action_apply] at ht
      simpa [Pi.single_apply, mul_ite, ite_mul] using ht
    have hcol (j : J) : ∃ b, Q b j ≠ 0 := by
      by_contra! hzero
      have he := sum_mul_column_eq Q hQ j j
      simp [hzero] at he
    choose f hf using hcol
    have hP0 (j : J) (a : T) (ha : a ≠ e (f j)) : P a (e j) = 0 :=
      (mul_eq_zero.mp (hprod a (f j) j ha)).resolve_right (hf j)
    have hPsq (j : J) : P (e (f j)) (e j) * P (e (f j)) (e j) = 1 := by
      have he := sum_mul_column_eq P hP (e j) (e j)
      rw [Finset.sum_eq_single (e (f j))] at he
      · simpa using he
      · intro a _ ha
        rw [hP0 j a ha, zero_mul]
      · simp
    have hPn (j : J) : P (e (f j)) (e j) ≠ 0 := by
      intro he
      simpa [he] using hPsq j
    have hQ0 (j b : J) (hb : b ≠ f j) : Q b j = 0 :=
      (mul_eq_zero.mp (hprod (e (f j)) b j (by
        intro he
        exact hb (e.injective he).symm))).resolve_left (hPn j)
    have hQsq (j : J) : Q (f j) j * Q (f j) j = 1 := by
      have he := sum_mul_column_eq Q hQ j j
      rw [Finset.sum_eq_single (f j)] at he
      · simpa using he
      · intro b _ hb
        rw [hQ0 j b hb, zero_mul]
      · simp
    have hfi : Function.Injective f := by
      intro i j hij
      by_contra hne
      have he := sum_mul_column_eq Q hQ i j
      rw [if_neg hne, Finset.sum_eq_single (f i)] at he
      · rw [mul_eq_zero] at he
        exact he.elim (hf i) (fun hz ↦ hf j (hij ▸ hz))
      · intro b _ hb
        rw [hQ0 i b hb, zero_mul]
      · simp
    obtain ⟨d, hd⟩ := Classical.skolem.mp (fun j ↦ sign_of_square_one _ (hPsq j))
    obtain ⟨c, hc⟩ := Classical.skolem.mp (fun j ↦ sign_of_square_one _ (hQsq j))
    let σ := Equiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩
    refine ⟨σ, d, c, ?_, ?_⟩
    · intro a j
      change P a (e j) = if a = e (f j) then ((d j : ℤ) : ℝ) else 0
      by_cases ha : a = e (f j)
      · subst a
        rw [if_pos rfl]
        exact hd j
      · exact (hP0 j a ha).trans (if_neg ha).symm
    · intro b j
      change Q b j = if b = f j then ((c j : ℤ) : ℝ) else 0
      by_cases hb : b = f j
      · subst b
        rw [if_pos rfl]
        exact hc j
      · exact (hQ0 j b hb).trans (if_neg hb).symm
  · rintro ⟨σ, d, c, h₁, h₂⟩ t a b hab
    rw [orthogonalProductSplitDiagonal_action_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : b = σ j
    · have ha : a ≠ e (σ j) := by simpa only [← h] using hab
      rw [h₁ a j, if_neg ha, zero_mul, zero_mul]
    · rw [h₂ b j, if_neg h, mul_zero]

/-- The induced action on the split directions is the coordinate
permutation with the product of the two column signs. The formula
specifies the action on the entire split Cartan Lie algebra.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_splitDiagonal_action_of_signedColumns (e : J ↪ T)
    (P : Matrix T T ℝ) (Q : Matrix J J ℝ) (σ : Equiv.Perm J) (d c : J → ℤˣ)
    (hP : ∀ a j, P a (e j) = if a = e (σ j) then ((d j : ℤ) : ℝ) else 0)
    (hQ : ∀ b j, Q b j = if b = σ j then ((c j : ℤ) : ℝ) else 0)
    (t : J → ℝ) :
    P * orthogonalProductSplitDiagonal e t * Qᵀ =
      orthogonalProductSplitDiagonal e
        (fun b ↦ ((d (σ.symm b) : ℤ) : ℝ) * ((c (σ.symm b) : ℤ) : ℝ) * t (σ.symm b)) := by
  classical
  ext a b
  rw [orthogonalProductSplitDiagonal_action_apply, Finset.sum_eq_single (σ.symm b)]
  · change (P a (e (σ.symm b)) * t (σ.symm b)) * Q b (σ.symm b) =
      if a = e b then ((d (σ.symm b) : ℤ) : ℝ) * ((c (σ.symm b) : ℤ) : ℝ) *
        t (σ.symm b) else 0
    rw [hP, hQ, σ.apply_symm_apply, if_pos rfl]
    split_ifs <;> ring
  · intro j _ hj
    have hne : b ≠ σ j := fun he ↦ hj ((σ.symm_apply_apply j).symm.trans (congrArg σ.symm he.symm))
    rw [hQ, if_neg hne, mul_zero]
  · simp

/-- The compact product centralizes all split diagonal directions
exactly when the shared columns are diagonal and have the same signs
in the two factors.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem orthogonalProduct_centralizes_splitDiagonal_iff (e : J ↪ T)
    (P : Matrix T T ℝ) (Q : Matrix J J ℝ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (∀ t : J → ℝ, P * orthogonalProductSplitDiagonal e t * Qᵀ = orthogonalProductSplitDiagonal e t) ↔
    ∃ d : J → ℤˣ,
      (∀ a j, P a (e j) = if a = e j then ((d j : ℤ) : ℝ) else 0) ∧
      ∀ b j, Q b j = if b = j then ((d j : ℤ) : ℝ) else 0 := by
  classical
  constructor
  · intro h
    have hpres (t : J → ℝ) (a : T) (b : J) (hab : a ≠ e b) :
        (P * orthogonalProductSplitDiagonal e t * Qᵀ) a b = 0 := by
      rw [h]
      exact if_neg hab
    obtain ⟨σ, d, c, h₁, h₂⟩ := (orthogonalProduct_preserves_splitDiagonal_iff e P Q hP hQ).mp hpres
    have hact (j : J) : ((d j : ℤ) : ℝ) * ((c j : ℤ) : ℝ) =
        (Pi.single j 1 : J → ℝ) (σ j) := by
      have he := congrArg (fun X : Matrix T J ℝ ↦ X (e (σ j)) (σ j)) (h (Pi.single j 1))
      rw [orthogonalProduct_splitDiagonal_action_of_signedColumns e P Q σ d c h₁ h₂] at he
      simpa [orthogonalProductSplitDiagonal] using he
    have he (j : J) : σ j = j := by
      by_contra hn
      have hz := hact j
      rw [Pi.single_apply, if_neg hn] at hz
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero (d j)))
        (Int.cast_ne_zero.mpr (Units.ne_zero (c j))) hz
    have hd (j : J) : d j = c j := by
      have hz := hact j
      rw [he, Pi.single_eq_same] at hz
      rcases Int.units_eq_one_or (d j) with hd | hd <;> rcases Int.units_eq_one_or (c j) with hc | hc
      · exact hd.trans hc.symm
      · norm_num [hd, hc] at hz
      · norm_num [hd, hc] at hz
      · exact hd.trans hc.symm
    exact ⟨d, fun a j ↦ by rw [h₁, he], fun b j ↦ by rw [h₂, he, hd]⟩
  · rintro ⟨d, h₁, h₂⟩ t
    have h := orthogonalProduct_splitDiagonal_action_of_signedColumns e P Q 1 d d h₁ h₂ t
    rw [h]
    congr 1
    funext j
    change ((d j : ℤ) : ℝ) * ((d j : ℤ) : ℝ) * t j = t j
    rcases Int.units_eq_one_or (d j) with hd | hd <;> norm_num [hd]

end Langlands.RealCoveringGroups
