import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates

/-! # The split orthogonal short-root action of the rank-one group

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace Langlands.RealCoveringGroups

private def traceZeroCoordinates (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v 0, v 1 + v 2; v 1 - v 2, -v 0]

private theorem traceZeroCoordinates_injective : Function.Injective traceZeroCoordinates := by
  intro v w h
  have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
  have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) h
  have h₂ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) h
  simp [traceZeroCoordinates] at h₀ h₁ h₂
  funext i
  fin_cases i
  · exact h₀
  · change v 1 = w 1
    linarith
  · change v 2 = w 2
    linarith

private def shortRootMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  !![a*d + b*c, b*d - a*c, -b*d - a*c;
     c*d - a*b, (a^2 - b^2 + d^2 - c^2)/2, (a^2 + b^2 - d^2 - c^2)/2;
     -a*b - c*d, (a^2 - b^2 - d^2 + c^2)/2, (a^2 + b^2 + d^2 + c^2)/2]

private theorem traceZeroCoordinates_shortRootMatrix (g : RealCoveringGroup.RealSL 2)
    (v : Fin 3 → ℝ) :
    traceZeroCoordinates (shortRootMatrix g.val *ᵥ v) =
      g.val * traceZeroCoordinates v * (g⁻¹).val := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceZeroCoordinates, shortRootMatrix, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private theorem det_shortRootMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (shortRootMatrix A).det = A.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [shortRootMatrix]
  ring

/-- The action of the rank-one group on trace-zero matrices in
coordinates $(x,y,z)$ given by `[[x,y+z],[y-z,-x]]`.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
def orthogonalShortRootSL2 :
    RealCoveringGroup.RealSL 2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨shortRootMatrix g.val, by rw [det_shortRootMatrix, g.property, one_pow]⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change shortRootMatrix (1 : RealCoveringGroup.RealSL 2).val *ᵥ Pi.single i 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single i 1
    apply traceZeroCoordinates_injective
    rw [traceZeroCoordinates_shortRootMatrix, Matrix.one_mulVec]
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change shortRootMatrix (g * h).val *ᵥ _ =
      (shortRootMatrix g.val * shortRootMatrix h.val) *ᵥ _
    apply traceZeroCoordinates_injective
    rw [← Matrix.mulVec_mulVec, traceZeroCoordinates_shortRootMatrix,
      traceZeroCoordinates_shortRootMatrix, traceZeroCoordinates_shortRootMatrix]
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

private def shortRootForm : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

/-- The matrix entries of the short-root inclusion are continuous.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem continuous_orthogonalShortRootSL2_matrix :
    Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ (orthogonalShortRootSL2 g).val) := by
  change Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ shortRootMatrix g.val)
  have h (i j : Fin 2) : Continuous (fun g : RealCoveringGroup.RealSL 2 ↦ g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shortRootMatrix] <;> fun_prop

private theorem shortRootMatrix_preserves_form (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (shortRootMatrix A)ᵀ * shortRootForm * shortRootMatrix A = A.det ^ 2 • shortRootForm := by
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shortRootMatrix, shortRootForm, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three] <;> ring

/-- The determinant-one rank-one action preserves the signature
$(2,1)$ form on the trace-zero matrices.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootSL2_preserves_form (g : RealCoveringGroup.RealSL 2) :
    (orthogonalShortRootSL2 g).valᵀ * Matrix.diagonal ![1, 1, -1] *
      (orthogonalShortRootSL2 g).val = Matrix.diagonal ![1, 1, -1] := by
  change (shortRootMatrix g.val)ᵀ * shortRootForm * shortRootMatrix g.val = shortRootForm
  rw [shortRootMatrix_preserves_form, g.property, one_pow, one_smul]

/-- Transposition intertwines the rank-one action on the definite
coordinates, hence so does inverse transposition.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootSL2_transpose (g : RealCoveringGroup.RealSL 2) :
    orthogonalShortRootSL2 (Matrix.SpecialLinearGroup.transpose g) =
      Matrix.SpecialLinearGroup.transpose (orthogonalShortRootSL2 g) := by
  apply Subtype.ext
  change shortRootMatrix g.valᵀ = (shortRootMatrix g.val)ᵀ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shortRootMatrix] <;> ring

/-- On the two positive coordinates, the short-root rotation has
twice the rank-one angle. The negative coordinate is fixed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootSL2_rotation (t : ℝ) :
    (orthogonalShortRootSL2 (sl2Rotation t)).val =
      !![Real.cos (2*t), Real.sin (2*t), 0;
         -Real.sin (2*t), Real.cos (2*t), 0;
         0, 0, 1] := by
  change shortRootMatrix (sl2Rotation t).val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shortRootMatrix, sl2Rotation, Real.cos_two_mul, Real.sin_two_mul] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

/-- The split diagonal of the rank-one group acts on the shared
positive and negative axes by a hyperbolic block of parameter $2t$.
The additional positive axis is fixed.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem orthogonalShortRootSL2_diagonal (t : ℝ) :
    (orthogonalShortRootSL2 (sl2Diagonal t)).val =
      !![1, 0, 0;
         0, Real.cosh (2*t), Real.sinh (2*t);
         0, Real.sinh (2*t), Real.cosh (2*t)] := by
  have hp : Real.exp (2 * t) = (Real.exp t)^2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have hn : Real.exp (-(2 * t)) = ((Real.exp t)⁻¹)^2 := by
    rw [Real.exp_neg, hp, inv_pow]
  have hdiag : (sl2Diagonal t).val = !![Real.exp t, 0; 0, (Real.exp t)⁻¹] := by
    rw [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']
  change shortRootMatrix (sl2Diagonal t).val = _
  rw [hdiag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shortRootMatrix, Real.cosh_eq, Real.sinh_eq, hp, hn]

end Langlands.RealCoveringGroups
