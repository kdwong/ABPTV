import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootBlockCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan

/-! # Extending Cartan matrices on selected paired planes

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {A B U V P Q : Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
    [DecidableEq P] [DecidableEq Q]

/-- An active paired Cartan matrix extends to the ambient paired
Cartan matrix whose complementary parameters are one on the
diagonal and zero off the diagonal.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalRootBlockCoordinates_extend_splitCartan
    (p : A ⊕ U ≃ P) (q : B ⊕ V ≃ Q) (e : Q ↪ P) (k : B ↪ A)
    (hpair : ∀ j, p (.inl (k j)) = e (q (.inl j))) (a b : B → ℝ) :
    (Matrix.fromBlocks (orthogonalSplitCartanMatrix k a b) 0 0
      (1 : Matrix (U ⊕ V) (U ⊕ V) ℝ)).submatrix
        (orthogonalRootBlockCoordinates p q).symm (orthogonalRootBlockCoordinates p q).symm =
    orthogonalSplitCartanMatrix e
      (fun j ↦ Sum.elim a (fun _ ↦ 1) (q.symm j))
      (fun j ↦ Sum.elim b (fun _ ↦ 0) (q.symm j)) := by
  classical
  let aQ (j : Q) := Sum.elim a (fun _ ↦ 1) (q.symm j)
  let bQ (j : Q) := Sum.elim b (fun _ ↦ 0) (q.symm j)
  let aP (i : P) := Sum.elim (Function.extend k a (fun _ ↦ 1)) (fun _ ↦ 1) (p.symm i)
  have hext : Function.extend e aQ (fun _ ↦ 1) = aP := by
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [e.injective.extend_apply]
      obtain ⟨j, rfl⟩ := q.surjective j
      cases j with
      | inl j =>
        simp [aQ, aP, ← hpair j, k.injective.extend_apply]
      | inr v =>
        obtain ⟨i, hi⟩ := p.surjective (e (q (.inr v)))
        rw [← hi]
        cases i with
        | inl i =>
          have hik : ¬∃ j, k j = i := by
            rintro ⟨j, rfl⟩
            exact Sum.inl_ne_inr (q.injective (e.injective ((hpair j).symm.trans hi)))
          simp [aQ, aP, Function.extend_apply' _ _ _ hik]
        | inr u => simp [aQ, aP]
    · rw [Function.extend_apply' _ _ _ hi]
      obtain ⟨i, rfl⟩ := p.surjective i
      cases i with
      | inl i =>
        have hik : ¬∃ j, k j = i := by
          rintro ⟨j, rfl⟩
          exact hi ⟨q (.inl j), (hpair j).symm⟩
        simp [aP, Function.extend_apply' _ _ _ hik]
      | inr u => simp [aP]
  change _ = orthogonalSplitCartanMatrix e aQ bQ
  rw [orthogonalSplitCartanMatrix_blocks k, orthogonalSplitCartanMatrix_blocks e, hext]
  ext i j
  obtain ⟨i, rfl⟩ := (Equiv.sumCongr p q).surjective i
  obtain ⟨j, rfl⟩ := (Equiv.sumCongr p q).surjective j
  rcases i with ((i | i) | (i | i)) <;> rcases j with ((j | j) | (j | j)) <;>
    simp [orthogonalRootBlockCoordinates, Equiv.sumSumSumComm, Matrix.submatrix_apply,
      Matrix.diagonal_apply, Matrix.one_apply, orthogonalProductSplitDiagonal,
      aQ, bQ, aP, ← hpair, p.injective.eq_iff, q.injective.eq_iff]

/-- When the pairing respects the active and complementary coordinates,
the full Cartan matrix is the direct sum of the Cartan matrices on
these two spaces.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalRootBlockCoordinates_splitCartan [Fintype U] [Fintype V]
    (p : A ⊕ U ≃ P) (q : B ⊕ V ≃ Q) (e : Q ↪ P) (k : B ↪ A) (c : V ↪ U)
    (hk : ∀ j, p (.inl (k j)) = e (q (.inl j)))
    (hc : ∀ j, p (.inr (c j)) = e (q (.inr j))) (a b : Q → ℝ) :
    (orthogonalSplitCartanMatrix e a b).submatrix
      (orthogonalRootBlockCoordinates p q) (orthogonalRootBlockCoordinates p q) =
    Matrix.fromBlocks
      (orthogonalSplitCartanMatrix k (fun j ↦ a (q (.inl j))) (fun j ↦ b (q (.inl j)))) 0 0
      (orthogonalSplitCartanMatrix c (fun j ↦ a (q (.inr j))) (fun j ↦ b (q (.inr j)))) := by
  classical
  let a₁ (j : B) := a (q (.inl j))
  let a₂ (j : V) := a (q (.inr j))
  have hleft (i : A) :
      Function.extend e a (fun _ ↦ 1) (p (.inl i)) = Function.extend k a₁ (fun _ ↦ 1) i := by
    by_cases hi : ∃ j, k j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hk, e.injective.extend_apply, k.injective.extend_apply]
    · have he : ¬ ∃ j, e j = p (.inl i) := by
        rintro ⟨j, hj⟩
        obtain ⟨j, rfl⟩ := q.surjective j
        rcases j with j | j
        · exact hi ⟨j, Sum.inl.inj (p.injective ((hk j).trans hj))⟩
        · exact Sum.inr_ne_inl (p.injective ((hc j).trans hj))
      rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ hi]
  have hright (i : U) :
      Function.extend e a (fun _ ↦ 1) (p (.inr i)) = Function.extend c a₂ (fun _ ↦ 1) i := by
    by_cases hi : ∃ j, c j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hc, e.injective.extend_apply, c.injective.extend_apply]
    · have he : ¬ ∃ j, e j = p (.inr i) := by
        rintro ⟨j, hj⟩
        obtain ⟨j, rfl⟩ := q.surjective j
        rcases j with j | j
        · exact Sum.inl_ne_inr (p.injective ((hk j).trans hj))
        · exact hi ⟨j, Sum.inr.inj (p.injective ((hc j).trans hj))⟩
      rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ hi]
  rw [orthogonalSplitCartanMatrix_blocks e, orthogonalSplitCartanMatrix_blocks k,
    orthogonalSplitCartanMatrix_blocks c]
  ext i j
  rcases i with ((i | i) | (i | i)) <;> rcases j with ((j | j) | (j | j)) <;>
    simp [orthogonalRootBlockCoordinates, Equiv.sumSumSumComm, Matrix.submatrix_apply,
      Matrix.diagonal_apply, orthogonalProductSplitDiagonal, hleft, hright,
      ← hk, ← hc, p.injective.eq_iff, q.injective.eq_iff, a₁, a₂]

end Langlands.RealCoveringGroups
