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
