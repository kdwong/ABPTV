import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongSumRootSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootBlockCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearBlockExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanBlockExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! # The long-root action on two ambient orthogonal planes

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {P Q U V : Type*}
  [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]

local notation "F" => Fin 2
local notation "SL2" => RealCoveringGroup.RealSL 2

private def longRootSL2 (sumRoot : Bool) :
    SL2 →* Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ :=
  if sumRoot then orthogonalLongSumRootSL2 else orthogonalLongRootSL2

/-- Extend a long-root rank-one action by the identity away from the
two specified positive and negative coordinate planes. The Boolean
parameter selects the sum root when true and the difference root
when false.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalLongRootPlaneInclusion (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) :
    SL2 →* Matrix.SpecialLinearGroup (P ⊕ Q) ℝ :=
  (specialLinearExtendByIdentity (orthogonalRootBlockCoordinates p q)).comp
    (longRootSL2 sumRoot)

/-- Extension to the ambient orthogonal space preserves continuity
of the long-root matrix action.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem continuous_orthogonalLongRootPlaneInclusion_matrix (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) :
    Continuous (fun g : SL2 ↦ (orthogonalLongRootPlaneInclusion sumRoot p q g).val) := by
  have h : Continuous (fun g : SL2 ↦ (longRootSL2 sumRoot g).val) := by
    cases sumRoot
    · exact continuous_orthogonalLongRootSL2_matrix
    · exact continuous_orthogonalLongSumRootSL2_matrix
  change Continuous (fun g ↦
    (specialLinearExtendByIdentity (orthogonalRootBlockCoordinates p q) (longRootSL2 sumRoot g)).val)
  simp_rw [specialLinearExtendByIdentity_matrix]
  exact (h.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix _ _

/-- The ambient long-root inclusion preserves the signature form.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_preserves_form (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) (g : SL2) :
    (orthogonalLongRootPlaneInclusion sumRoot p q g).valᵀ *
      LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ *
      (orthogonalLongRootPlaneInclusion sumRoot p q g).val =
      LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ := by
  apply specialLinearExtendByIdentity_preserves_form (orthogonalRootBlockCoordinates p q) _
    (LieAlgebra.Orthogonal.indefiniteDiagonal F F ℝ)
    (LieAlgebra.Orthogonal.indefiniteDiagonal U V ℝ)
    (orthogonalRootBlockCoordinates_form p q) (longRootSL2 sumRoot g)
  cases sumRoot
  · exact orthogonalLongRootSL2_preserves_form g
  · exact orthogonalLongSumRootSL2_preserves_form g

/-- The ambient long-root inclusion intertwines transposition.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_transpose (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) (g : SL2) :
    orthogonalLongRootPlaneInclusion sumRoot p q (Matrix.SpecialLinearGroup.transpose g) =
      Matrix.SpecialLinearGroup.transpose (orthogonalLongRootPlaneInclusion sumRoot p q g) := by
  change specialLinearExtendByIdentity _ (longRootSL2 sumRoot (Matrix.SpecialLinearGroup.transpose g)) =
    Matrix.SpecialLinearGroup.transpose (specialLinearExtendByIdentity _ (longRootSL2 sumRoot g))
  rw [← specialLinearExtendByIdentity_transpose]
  congr 1
  cases sumRoot
  · exact orthogonalLongRootSL2_transpose g
  · exact orthogonalLongSumRootSL2_transpose g

/-- The compact element of the ambient long-root inclusion is the
pair of coordinate-plane rotations with the two prescribed angles.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_rotation (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) (t : ℝ) :
    (orthogonalLongRootPlaneInclusion sumRoot p q (sl2Rotation t)).val =
      orthogonalProductBlockMatrix (typeACompactPlaneRotation p t,
        typeACompactPlaneRotation q (if sumRoot then -t else t)) := by
  have h : (longRootSL2 sumRoot (sl2Rotation t)).val =
      Matrix.fromBlocks (sl2Rotation t).val 0 0 (sl2Rotation (if sumRoot then -t else t)).val := by
    cases sumRoot
    · exact orthogonalLongRootSL2_rotation t
    · exact orthogonalLongSumRootSL2_rotation t
  change (specialLinearExtendByIdentity _ (longRootSL2 sumRoot (sl2Rotation t))).val = _
  rw [specialLinearExtendByIdentity_matrix, h, ← Matrix.fromBlocks_one,
    orthogonalRootBlockCoordinates_blockDiagonal]
  rfl

/-- On the ambient split Cartan, the extended long-root action
on the split diagonal has parameters $t,-t$ for the difference
root and $t,t$ for the sum root. The complementary pairs are fixed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_diagonal (sumRoot : Bool)
    (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) (e : Q ↪ P)
    (hpair : ∀ i, p (.inl i) = e (q (.inl i))) (t : ℝ) :
    let a : F → ℝ := fun _ ↦ Real.cosh t
    let b : F → ℝ := fun j ↦ if j = 0 ∨ sumRoot = true then Real.sinh t else -Real.sinh t
    (orthogonalLongRootPlaneInclusion sumRoot p q (sl2Diagonal t)).val =
      orthogonalSplitCartanMatrix e (fun j ↦ Sum.elim a (fun _ ↦ 1) (q.symm j))
        (fun j ↦ Sum.elim b (fun _ ↦ 0) (q.symm j)) := by
  intro a b
  let k : F ↪ F := Function.Embedding.refl F
  have hk : Function.extend k a (fun _ ↦ 1) = a := by
    funext j
    exact k.injective.extend_apply a _ j
  have hD : orthogonalProductSplitDiagonal k b = Matrix.diagonal b := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [orthogonalProductSplitDiagonal, k]
    · simp [orthogonalProductSplitDiagonal, k, h]
  have hlocal : (longRootSL2 sumRoot (sl2Diagonal t)).val =
      orthogonalSplitCartanMatrix k a b := by
    rw [orthogonalSplitCartanMatrix_blocks, hk, hD, Matrix.diagonal_transpose]
    cases sumRoot
    · change (orthogonalLongRootSL2 (sl2Diagonal t)).val = _
      rw [orthogonalLongRootSL2_diagonal]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [a, b]
    · change (orthogonalLongSumRootSL2 (sl2Diagonal t)).val = _
      rw [orthogonalLongSumRootSL2_diagonal]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [a, b]
  change (specialLinearExtendByIdentity _ (longRootSL2 sumRoot (sl2Diagonal t))).val = _
  rw [specialLinearExtendByIdentity_matrix, hlocal]
  exact orthogonalRootBlockCoordinates_extend_splitCartan p q e k hpair a b

/-- The full paired Cartan acts on the upper unipotent subgroup of
the long-root inclusion by the difference or sum character of the
two chosen active parameters.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalLongRootPlaneInclusion_cartan_mul_unipotent
    (sumRoot : Bool) (p : F ⊕ U ≃ P) (q : F ⊕ V ≃ Q) (e : Q ↪ P) (c : V ↪ U)
    (hk : ∀ j, p (.inl j) = e (q (.inl j))) (hc : ∀ j, p (.inr (c j)) = e (q (.inr j)))
    (x : Q → ℝ) (u : ℝ) :
    let A := orthogonalSplitCartanMatrix e (Real.cosh ∘ x) (Real.sinh ∘ x)
    let x₀ := x (q (.inl 0))
    let x₁ := x (q (.inl 1))
    let v := Real.exp (if sumRoot then x₀ + x₁ else x₀ - x₁) * u
    A * (orthogonalLongRootPlaneInclusion sumRoot p q (sl2Unipotent u)).val =
      (orthogonalLongRootPlaneInclusion sumRoot p q (sl2Unipotent v)).val * A := by
  intro A x₀ x₁ v
  let k : F ↪ F := Function.Embedding.refl F
  let a : F → ℝ := fun j ↦ Real.cosh (x (q (.inl j)))
  let b : F → ℝ := fun j ↦ Real.sinh (x (q (.inl j)))
  let C := orthogonalSplitCartanMatrix c (fun j ↦ Real.cosh (x (q (.inr j))))
    (fun j ↦ Real.sinh (x (q (.inr j))))
  have hT : orthogonalSplitCartanMatrix k a b = orthogonalLongSplitCartan x₀ x₁ := by
    have ha : Function.extend k a (fun _ ↦ 1) = a := by
      funext j
      exact k.injective.extend_apply a _ j
    have hb : orthogonalProductSplitDiagonal k b = Matrix.diagonal b := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [orthogonalProductSplitDiagonal, k]
      · simp [orthogonalProductSplitDiagonal, k, hij]
    rw [orthogonalSplitCartanMatrix_blocks, ha, hb, Matrix.diagonal_transpose]
    unfold orthogonalLongSplitCartan
    congr 1 <;> congr 1 <;> funext j <;> fin_cases j <;> rfl
  have hS : A.submatrix (orthogonalRootBlockCoordinates p q) (orthogonalRootBlockCoordinates p q) =
      Matrix.fromBlocks (orthogonalLongSplitCartan x₀ x₁) 0 0 C := by
    rw [← hT]
    exact orthogonalRootBlockCoordinates_splitCartan p q e k c hk hc _ _
  change A * (specialLinearExtendByIdentity _ (longRootSL2 sumRoot (sl2Unipotent u))).val =
    (specialLinearExtendByIdentity _ (longRootSL2 sumRoot (sl2Unipotent v))).val * A
  apply specialLinearExtendByIdentity_mul_eq _ A _ C hS
  cases sumRoot
  · exact orthogonalLongRootSL2_cartan_mul_unipotent x₀ x₁ u
  · exact orthogonalLongSumRootSL2_cartan_mul_unipotent x₀ x₁ u

end Langlands.RealCoveringGroups
