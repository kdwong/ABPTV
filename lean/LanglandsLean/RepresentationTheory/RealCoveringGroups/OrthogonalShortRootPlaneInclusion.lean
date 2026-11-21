import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalShortRootSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootBlockCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearBlockExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanBlockExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! # The short-root action on ambient orthogonal coordinates

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {P Q U V : Type*}
  [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]

local notation "F" => Fin 2
local notation "SL2" => RealCoveringGroup.RealSL 2

private def shortRootCoordinateOrder : F ⊕ Unit ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.refl F) finOneEquiv.symm).trans finSumFinEquiv

private def shortRootFullCoordinates (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) :
    Fin 3 ⊕ (U ⊕ V) ≃ P ⊕ Q :=
  (Equiv.sumCongr shortRootCoordinateOrder.symm (Equiv.refl (U ⊕ V))).trans
    (orthogonalRootBlockCoordinates p q)

private theorem shortRootCoordinateOrder_inl (i : F) :
    shortRootCoordinateOrder (.inl i) = i.castSucc := by
  rfl

private theorem shortRootCoordinateOrder_inr (u : Unit) :
    shortRootCoordinateOrder (.inr u) = 2 := by
  cases u
  rfl

private theorem shortRootForm_reindex :
    (Matrix.diagonal ![(1 : ℝ), 1, -1]).submatrix
      shortRootCoordinateOrder shortRootCoordinateOrder =
    LieAlgebra.Orthogonal.indefiniteDiagonal F Unit ℝ := by
  rw [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  rcases i with i | u
  · change (![1, 1, -1] : Fin 3 → ℝ) (shortRootCoordinateOrder (.inl i)) = 1
    rw [shortRootCoordinateOrder_inl]
    fin_cases i <;> rfl
  · rw [Function.comp_apply, shortRootCoordinateOrder_inr]
    rfl

private theorem submatrix_blockDiagonal_sumCongr {X Y C : Type*} (e : X ≃ Y)
    (A : Matrix Y Y ℝ) (B : Matrix C C ℝ) :
    (Matrix.fromBlocks A 0 0 B).submatrix (Equiv.sumCongr e (Equiv.refl C))
      (Equiv.sumCongr e (Equiv.refl C)) =
    Matrix.fromBlocks (A.submatrix e e) 0 0 B := by
  ext (i | i) (j | j) <;> simp

/-- The standard short-root action extended by the identity outside
its two positive coordinates and one negative coordinate.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalShortRootPlaneInclusion (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) :
    SL2 →* Matrix.SpecialLinearGroup (P ⊕ Q) ℝ :=
  (specialLinearExtendByIdentity (shortRootFullCoordinates p q)).comp orthogonalShortRootSL2

/-- Extension to the ambient orthogonal space preserves continuity
of the short-root matrix action.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem continuous_orthogonalShortRootPlaneInclusion_matrix
    (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) :
    Continuous (fun g : SL2 ↦ (orthogonalShortRootPlaneInclusion p q g).val) := by
  change Continuous (fun g ↦
    (specialLinearExtendByIdentity (shortRootFullCoordinates p q) (orthogonalShortRootSL2 g)).val)
  simp_rw [specialLinearExtendByIdentity_matrix]
  exact (continuous_orthogonalShortRootSL2_matrix.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_submatrix _ _

/-- The ambient short-root inclusion preserves the signature form.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_preserves_form (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q)
    (g : SL2) :
    (orthogonalShortRootPlaneInclusion p q g).valᵀ *
      LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ *
      (orthogonalShortRootPlaneInclusion p q g).val =
      LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ := by
  have hA : (LieAlgebra.Orthogonal.indefiniteDiagonal F Unit ℝ).submatrix
      shortRootCoordinateOrder.symm shortRootCoordinateOrder.symm =
      Matrix.diagonal ![(1 : ℝ), 1, -1] := by
    rw [← shortRootForm_reindex, Matrix.submatrix_submatrix]
    simp
  apply specialLinearExtendByIdentity_preserves_form (shortRootFullCoordinates p q) _
    (Matrix.diagonal ![(1 : ℝ), 1, -1]) (LieAlgebra.Orthogonal.indefiniteDiagonal U V ℝ)
    _ (orthogonalShortRootSL2 g) (orthogonalShortRootSL2_preserves_form g)
  calc
    _ = ((LieAlgebra.Orthogonal.indefiniteDiagonal P Q ℝ).submatrix
        (orthogonalRootBlockCoordinates p q) (orthogonalRootBlockCoordinates p q)).submatrix
        (Equiv.sumCongr shortRootCoordinateOrder.symm (.refl _))
        (Equiv.sumCongr shortRootCoordinateOrder.symm (.refl _)) := rfl
    _ = _ := by
      rw [orthogonalRootBlockCoordinates_form, submatrix_blockDiagonal_sumCongr, hA]

/-- The ambient short-root action intertwines transposition.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_transpose (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q)
    (g : SL2) :
    orthogonalShortRootPlaneInclusion p q (Matrix.SpecialLinearGroup.transpose g) =
      Matrix.SpecialLinearGroup.transpose (orthogonalShortRootPlaneInclusion p q g) := by
  change specialLinearExtendByIdentity _ (orthogonalShortRootSL2 (Matrix.SpecialLinearGroup.transpose g)) =
    Matrix.SpecialLinearGroup.transpose (specialLinearExtendByIdentity _ (orthogonalShortRootSL2 g))
  rw [orthogonalShortRootSL2_transpose, specialLinearExtendByIdentity_transpose]

private theorem shortRootRotation_reindex (t : ℝ) :
    ((orthogonalShortRootSL2 (sl2Rotation t)).val).submatrix
      shortRootCoordinateOrder shortRootCoordinateOrder =
      Matrix.fromBlocks (sl2Rotation (2 * t)).val 0 0 (1 : Matrix Unit Unit ℝ) := by
  rw [orthogonalShortRootSL2_rotation]
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · simp [shortRootCoordinateOrder_inr]

/-- The compact element of the ambient short-root inclusion rotates
the chosen positive plane by twice the parameter and fixes the
entire negative coordinate space.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_rotation (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q)
    (t : ℝ) :
    (orthogonalShortRootPlaneInclusion p q (sl2Rotation t)).val =
      orthogonalProductBlockMatrix (typeACompactPlaneRotation p (2 * t), (1 :
        Matrix.specialOrthogonalGroup Q ℝ)) := by
  change (specialLinearExtendByIdentity (shortRootFullCoordinates p q)
    (orthogonalShortRootSL2 (sl2Rotation t))).val = _
  rw [specialLinearExtendByIdentity_matrix]
  change ((Matrix.fromBlocks (orthogonalShortRootSL2 (sl2Rotation t)).val 0 0
    (1 : Matrix (U ⊕ V) (U ⊕ V) ℝ)).submatrix
    (Equiv.sumCongr shortRootCoordinateOrder (.refl _))
    (Equiv.sumCongr shortRootCoordinateOrder (.refl _))).submatrix
    (orthogonalRootBlockCoordinates p q).symm (orthogonalRootBlockCoordinates p q).symm = _
  rw [submatrix_blockDiagonal_sumCongr, shortRootRotation_reindex, ← Matrix.fromBlocks_one,
    orthogonalRootBlockCoordinates_blockDiagonal, Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]
  rfl

private def shortRootPairing : Unit ↪ F :=
  ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private theorem shortRootDiagonal_reindex (t : ℝ) :
    ((orthogonalShortRootSL2 (sl2Diagonal t)).val).submatrix
      shortRootCoordinateOrder shortRootCoordinateOrder =
      orthogonalSplitCartanMatrix shortRootPairing
        (fun _ ↦ Real.cosh (2 * t)) (fun _ ↦ Real.sinh (2 * t)) := by
  let a : Unit → ℝ := fun _ ↦ Real.cosh (2 * t)
  let b : Unit → ℝ := fun _ ↦ Real.sinh (2 * t)
  let k := shortRootPairing
  have hk (u : Unit) : k u = 1 := rfl
  have hzero : Function.extend k a (fun _ ↦ 1) 0 = 1 := by
    apply Function.extend_apply'
    rintro ⟨u, hu⟩
    exact (by decide : (1 : F) ≠ 0) hu
  have hone : Function.extend k a (fun _ ↦ 1) 1 = a () :=
    k.injective.extend_apply a _ ()
  change _ = orthogonalSplitCartanMatrix k a b
  rw [orthogonalShortRootSL2_diagonal, orthogonalSplitCartanMatrix_blocks]
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, shortRootCoordinateOrder_inl, hzero, hone, a]
  · fin_cases i <;>
      simp [Matrix.submatrix_apply, shortRootCoordinateOrder_inl, shortRootCoordinateOrder_inr,
        orthogonalProductSplitDiagonal, hk, b]
  · fin_cases j <;>
      simp [Matrix.submatrix_apply, shortRootCoordinateOrder_inl, shortRootCoordinateOrder_inr,
        orthogonalProductSplitDiagonal, hk, b]
  · simp [Matrix.submatrix_apply, shortRootCoordinateOrder_inr, a]

/-- The ambient short-root action on the split diagonal has hyperbolic
parameter $2t$ on its paired plane and fixes the complementary pairs.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_diagonal (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q)
    (e : Q ↪ P) (hpair : p (.inl 1) = e (q (.inl ()))) (t : ℝ) :
    let a : Unit → ℝ := fun _ ↦ Real.cosh (2 * t)
    let b : Unit → ℝ := fun _ ↦ Real.sinh (2 * t)
    (orthogonalShortRootPlaneInclusion p q (sl2Diagonal t)).val =
      orthogonalSplitCartanMatrix e (fun j ↦ Sum.elim a (fun _ ↦ 1) (q.symm j))
        (fun j ↦ Sum.elim b (fun _ ↦ 0) (q.symm j)) := by
  intro a b
  change (specialLinearExtendByIdentity (shortRootFullCoordinates p q)
    (orthogonalShortRootSL2 (sl2Diagonal t))).val = _
  rw [specialLinearExtendByIdentity_matrix]
  change ((Matrix.fromBlocks (orthogonalShortRootSL2 (sl2Diagonal t)).val 0 0
    (1 : Matrix (U ⊕ V) (U ⊕ V) ℝ)).submatrix
    (Equiv.sumCongr shortRootCoordinateOrder (.refl _))
    (Equiv.sumCongr shortRootCoordinateOrder (.refl _))).submatrix
    (orthogonalRootBlockCoordinates p q).symm (orthogonalRootBlockCoordinates p q).symm = _
  rw [submatrix_blockDiagonal_sumCongr, shortRootDiagonal_reindex]
  exact orthogonalRootBlockCoordinates_extend_splitCartan p q e shortRootPairing
    (fun j ↦ by cases j; exact hpair) a b

/-- The full paired Cartan acts on the upper unipotent subgroup of the
short-root inclusion by the character of its chosen paired coordinate.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootPlaneInclusion_cartan_mul_unipotent
    (p : F ⊕ U ≃ P) (q : Unit ⊕ V ≃ Q) (e : Q ↪ P) (c : V ↪ U)
    (hk : p (.inl 1) = e (q (.inl ()))) (hc : ∀ j, p (.inr (c j)) = e (q (.inr j)))
    (x : Q → ℝ) (u : ℝ) :
    let A := orthogonalSplitCartanMatrix e (Real.cosh ∘ x) (Real.sinh ∘ x)
    let x₀ := x (q (.inl ()))
    A * (orthogonalShortRootPlaneInclusion p q (sl2Unipotent u)).val =
      (orthogonalShortRootPlaneInclusion p q (sl2Unipotent (Real.exp x₀ * u))).val * A := by
  intro A x₀
  let t := x₀ / 2
  let C := orthogonalSplitCartanMatrix c (fun j ↦ Real.cosh (x (q (.inr j))))
    (fun j ↦ Real.sinh (x (q (.inr j))))
  have ht : 2 * t = x₀ := by dsimp [t]; ring
  have h₀ (j : Unit) : p (.inl (shortRootPairing j)) = e (q (.inl j)) := by
    cases j
    exact hk
  have hA : ((orthogonalShortRootSL2 (sl2Diagonal t)).val).submatrix
      shortRootCoordinateOrder shortRootCoordinateOrder =
      orthogonalSplitCartanMatrix shortRootPairing
        (fun j ↦ Real.cosh (x (q (.inl j)))) (fun j ↦ Real.sinh (x (q (.inl j)))) := by
    have hcos : (fun _ : Unit ↦ Real.cosh (2 * t)) = fun j ↦ Real.cosh (x (q (.inl j))) := by
      funext j
      cases j
      rw [ht]
    have hsin : (fun _ : Unit ↦ Real.sinh (2 * t)) = fun j ↦ Real.sinh (x (q (.inl j))) := by
      funext j
      cases j
      rw [ht]
    rw [shortRootDiagonal_reindex, hcos, hsin]
  have hS : A.submatrix (shortRootFullCoordinates p q) (shortRootFullCoordinates p q) =
      Matrix.fromBlocks (orthogonalShortRootSL2 (sl2Diagonal t)).val 0 0 C := by
    change (A.submatrix (orthogonalRootBlockCoordinates p q) (orthogonalRootBlockCoordinates p q)).submatrix
      (Equiv.sumCongr shortRootCoordinateOrder.symm (.refl _))
      (Equiv.sumCongr shortRootCoordinateOrder.symm (.refl _)) = _
    rw [orthogonalRootBlockCoordinates_splitCartan p q e shortRootPairing c h₀ hc,
      submatrix_blockDiagonal_sumCongr]
    simp only [Function.comp_apply]
    rw [← hA, Matrix.submatrix_submatrix]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply]
  change A * (specialLinearExtendByIdentity _ (orthogonalShortRootSL2 (sl2Unipotent u))).val =
    (specialLinearExtendByIdentity _ (orthogonalShortRootSL2 (sl2Unipotent (Real.exp x₀ * u)))).val * A
  apply specialLinearExtendByIdentity_mul_eq _ A _ C hS
  have h := congrArg (fun g : SL2 ↦ (orthogonalShortRootSL2 g).val) (sl2Diagonal_mul_unipotent t u)
  simpa only [ht, map_mul, Matrix.SpecialLinearGroup.coe_mul] using h

end Langlands.RealCoveringGroups
