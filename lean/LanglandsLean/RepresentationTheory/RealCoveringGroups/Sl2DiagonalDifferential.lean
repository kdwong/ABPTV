import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import Mathlib.Analysis.Matrix.Normed

/-!
# The original positive diagonal and its actual tangent

The home node is `unitary_shimura.sl2_tangent_matrix`, in
`RepresentationTheory.RealCoveringGroups`. ABPTV uses the diagonal
comparison immediately before (4.7), p. 711. These source differential
calculations are auxiliary background, not separately numbered results.

The existing `sl2Diagonal` is the literal diagonal matrix with entries
exp(t) and exp(-t) in Ma's original SL2. Its actual matrix coefficients
prove smoothness for the original atlas. The actual matrix-inclusion
differential identifies its tangent at zero with the original H.

## Conversion glossary

The source group, atlas, tangent space and matrix-inclusion differential
are unchanged. Mathlib's existing elementwise matrix norm retains the
original matrix topology. The continuous linear span map is the existing
one-dimensional derivative representation, and no diagonal group,
cocharacter, or alternative infinitesimal generator is introduced.
-/
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local instance sl2DiagonalLieGroupMinSmoothness : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) (minSmoothness ℝ 3)
    (RealCoveringGroup.RealSL 2) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem sl2Diagonal_matrix (t : ℝ) :
    (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp t, 0; 0, Real.exp (-t)] := by
  rw [sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe']
  simp only [Real.exp_neg]

/-- The existing positive diagonal curve is smooth in the original special-linear atlas.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem contMDiff_sl2Diagonal :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2Diagonal := by
  apply contMDiff_toRealSL_of_entries
  intro i j
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (fun t : ℝ ↦ (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simp_rw [sl2Diagonal_matrix]
  fin_cases i <;> fin_cases j
  · simpa using Real.contDiff_exp.contMDiff
  · simpa using (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ ↦ (0 : ℝ)))
  · simpa using (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ ↦ (0 : ℝ)))
  · simpa using! (Real.contDiff_exp.comp contDiff_neg).contMDiff

private theorem sl2Diagonal_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ ↦ (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ)) sl2H.val 0 := by
  simp_rw [sl2Diagonal_matrix]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [sl2H] using Real.hasDerivAt_exp (0 : ℝ)
  · simpa [sl2H] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [sl2H] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [sl2H] using!
      (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))

/-- The actual matrix-inclusion differential sends the positive diagonal tangent to the original
standard diagonal generator H.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLinearEquiv_diagonal_generator :
    sl2TangentLinearEquiv (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Diagonal 0 1) =
      sl2H := by
  apply Subtype.ext
  change sl2InclusionDifferential _ = _
  unfold sl2InclusionDifferential
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (f := sl2Diagonal)
    (g := fun g : RealCoveringGroup.RealSL 2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (contMDiff_sl2Inclusion.mdifferentiableAt (by simp))
    (contMDiff_sl2Diagonal.mdifferentiableAt (by simp)) 1
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun t ↦ (sl2Diagonal t : Matrix (Fin 2) (Fin 2) ℝ)) 0) 1 = _ at h
  erw [mfderiv_eq_fderiv, sl2Diagonal_hasDerivAt_zero.hasFDerivAt.fderiv] at h
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ sl2H.val) 1 = sl2H.val := by
    change (1 : ℝ) • sl2H.val = sl2H.val
    exact one_smul _ _
  have h' := h.symm.trans hspan
  erw [sl2Diagonal_zero] at h'
  exact h'

private theorem sl2Unipotent_matrix (t : ℝ) :
    (sl2Unipotent t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] := by
  rw [sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

/-- The upper unipotent curve is smooth in the original rank-one group.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem contMDiff_sl2Unipotent :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2Unipotent := by
  apply contMDiff_toRealSL_of_entries
  intro i j
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (fun t : ℝ ↦ (sl2Unipotent t : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simp_rw [sl2Unipotent_matrix]
  fin_cases i <;> fin_cases j
  · exact contMDiff_const
  · exact contMDiff_id
  · exact contMDiff_const
  · exact contMDiff_const

private theorem sl2Unipotent_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ ↦ (sl2Unipotent t : Matrix (Fin 2) (Fin 2) ℝ)) sl2E.val 0 := by
  simp_rw [sl2Unipotent_matrix]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const 0 1
  · exact hasDerivAt_id' 0
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 1

/-- The tangent to the upper unipotent curve is the standard upper
generator under the actual rank-one tangent Lie algebra equivalence.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLieEquiv_unipotent_generator :
    sl2TangentLieEquiv (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Unipotent 0 1) =
      sl2E := by
  apply Subtype.ext
  change sl2InclusionDifferential _ = _
  unfold sl2InclusionDifferential
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (f := sl2Unipotent)
    (g := fun g : RealCoveringGroup.RealSL 2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (contMDiff_sl2Inclusion.mdifferentiableAt (by simp))
    (contMDiff_sl2Unipotent.mdifferentiableAt (by simp)) 1
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun t ↦ (sl2Unipotent t : Matrix (Fin 2) (Fin 2) ℝ)) 0) 1 = _ at h
  erw [mfderiv_eq_fderiv, sl2Unipotent_hasDerivAt_zero.hasFDerivAt.fderiv] at h
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ sl2E.val) 1 = sl2E.val := by
    change (1 : ℝ) • sl2E.val = sl2E.val
    exact one_smul _ _
  have h' := h.symm.trans hspan
  erw [sl2Unipotent_zero] at h'
  exact h'

/-- The derivative of a smooth map along the upper unipotent curve is
its differential at the identity applied to the upper generator.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem hasDerivAt_comp_sl2Unipotent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : RealCoveringGroup.RealSL 2 → F)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) ∞ f) :
    HasDerivAt (f ∘ sl2Unipotent)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) f 1 (sl2TangentLieEquiv.symm sl2E)) 0 := by
  have hc := hf.comp contMDiff_sl2Unipotent
  have hd := (mdifferentiableAt_iff_differentiableAt.mp
    (hc.mdifferentiableAt (x := (0 : ℝ)) (by simp))).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv] at hd
  have he := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, F)) (f := sl2Unipotent) (g := f) 0
    (hf.mdifferentiableAt (by simp)) (contMDiff_sl2Unipotent.mdifferentiableAt (by simp)) 1
  erw [he, sl2Unipotent_zero] at hd
  rw [← sl2TangentLieEquiv_unipotent_generator, LieEquiv.symm_apply_apply]
  exact hd

end Langlands.RealCoveringGroups
