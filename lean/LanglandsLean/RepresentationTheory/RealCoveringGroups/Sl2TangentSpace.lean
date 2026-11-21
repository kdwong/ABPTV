import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual special-linear tangent space

The home node is `unitary_shimura.sl2_tangent_matrix`, in
`RepresentationTheory.RealCoveringGroups`.

ABPTV uses the standard matrix tangent-space identification following (4.3),
p. 710, and for the source rotations following (4.7), p. 711. The explicit
calculation here is auxiliary background, not a numbered theorem of ABPTV.

## Conversion glossary

`sl2InclusionDifferential` is the actual manifold derivative of the original
matrix inclusion, at the actual group identity, regarded as a real linear map.
`sl2TangentLinearEquiv` restricts this derivative to Mathlib's existing
trace-zero matrix space. The inverse formula is proved from this derivative;
it is not a replacement definition of the tangent space or of the Lie algebra.
The local matrix norm is the ordinary norm on the existing finite function
space and retains its original topology and scalar operations.

This module proves the linear equivalence. `Sl2LieAlgebra` proves that it
also preserves Mathlib's actual tangent Lie bracket.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix
open Set Filter Topology
namespace Langlands.RealCoveringGroups

local instance sl2TangentMatrixNormed : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))
local instance sl2TangentMatrixNormedSpace : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℝ))

private lemma sl2_extChart (g : RealCoveringGroup.RealSL 2) :
    (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) g : RealCoveringGroup.RealSL 2 → ℝ × ℝ × ℝ) =
      sl2Coordinates := by
  change (chartAt (ℝ × ℝ × ℝ) g : RealCoveringGroup.RealSL 2 → ℝ × ℝ × ℝ) = sl2Coordinates
  exact sl2Coordinates_isOpenEmbedding.singletonChartedSpace_chartAt_eq (x := g)

private lemma sl2_mfderiv_coordinates (g : RealCoveringGroup.RealSL 2) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Coordinates g =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  rw [← sl2_extChart g]
  exact mfderiv_extChartAt_self

private lemma sl2_entry_coordinates (i j : Fin 2) :
    (fun g : RealCoveringGroup.RealSL 2 => g i j) =
      (fun p : ℝ × ℝ × ℝ =>
        (!![p.1, p.1*p.2.2-p.2.1/(p.1^2+p.2.1^2);
            p.2.1, p.2.1*p.2.2+p.1/(p.1^2+p.2.1^2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∘ sl2Coordinates := by
  funext g
  have h := sl2CoordinatesHomeomorph_symm_coe (sl2CoordinatesHomeomorph g)
  rw [sl2CoordinatesHomeomorph.symm_apply_apply] at h
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) h

private def matrixAtCoordinates (p : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1, p.1*p.2.2-p.2.1/(p.1^2+p.2.1^2);
     p.2.1, p.2.1*p.2.2+p.1/(p.1^2+p.2.1^2)]

private def matrixTangent : (ℝ × ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := !![v.1, v.2.2 - v.2.1; v.2.1, -v.1]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_sub]

private lemma matrixAtCoordinates_derivative :
    HasFDerivAt matrixAtCoordinates matrixTangent.toContinuousLinearMap (1,0,0) := by
  let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let C : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let X : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have ha := A.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hc := C.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hx := X.hasFDerivAt (x := ((1,0,0) : ℝ × ℝ × ℝ))
  have hden := (ha.mul ha).add (hc.mul hc)
  have hne : (⇑A * ⇑A + ⇑C * ⇑C) (1,0,0) ≠ 0 := by simp [A,C]
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hne).comp (1,0,0) hden
  have hb := (ha.mul hx).sub (hc.mul hi)
  have hd := (hc.mul hx).add (ha.mul hi)
  apply hasFDerivAt_pi'.mpr
  intro i
  apply hasFDerivAt_pi'.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert! ha using 1
  · convert! hb using 1
    · funext p
      simp [matrixAtCoordinates, A, C, X, div_eq_mul_inv, pow_two]
    · apply ContinuousLinearMap.ext
      intro p
      simp [matrixTangent, LinearMap.toContinuousLinearMap, A, C, X]
      rfl
  · convert! hc using 1
  · convert! hd using 1
    · funext p
      simp [matrixAtCoordinates, A, C, X, div_eq_mul_inv, pow_two]
    · apply ContinuousLinearMap.ext
      intro p
      simp [matrixTangent, LinearMap.toContinuousLinearMap, A, C, X]
      rfl

private lemma sl2_inclusion_matrixAtCoordinates :
    (fun g : RealCoveringGroup.RealSL 2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) =
      matrixAtCoordinates ∘ sl2Coordinates := by
  funext g
  ext i j
  exact congrFun (sl2_entry_coordinates i j) g

private lemma sl2_inclusion_derivative_one :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun g : RealCoveringGroup.RealSL 2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      matrixTangent.toContinuousLinearMap := by
  have h0 : sl2Coordinates 1 = (1,0,0) := by
    simp [sl2Coordinates, sl2IwasawaUnipotentParameter]
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) matrixAtCoordinates (sl2Coordinates 1) := by
    rw [h0]
    exact matrixAtCoordinates_derivative.differentiableAt.mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      matrixAtCoordinates (sl2Coordinates 1) = matrixTangent.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, h0]
    exact matrixAtCoordinates_derivative.fderiv
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (1 : RealCoveringGroup.RealSL 2) hm (contMDiff_sl2Coordinates.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (matrixAtCoordinates ∘ sl2Coordinates) (1 : RealCoveringGroup.RealSL 2) :
    (ℝ × ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) = _ at h
  erw [hd, sl2_mfderiv_coordinates, ContinuousLinearMap.comp_id] at h
  erw [← sl2_inclusion_matrixAtCoordinates] at h
  exact h

/-- The real linear map underlying the actual derivative of the original matrix inclusion at the identity.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
def sl2InclusionDifferential :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2) →ₗ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ :=
  (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun g : RealCoveringGroup.RealSL 2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) 1).toLinearMap

/-- The actual inclusion differential has the displayed matrix in the existing global chart.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2InclusionDifferential_apply
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    sl2InclusionDifferential v = !![v.1, v.2.2-v.2.1; v.2.1, -v.1] := by
  unfold sl2InclusionDifferential
  erw [sl2_inclusion_derivative_one]
  rfl

/-- Every value of the actual inclusion differential has trace zero.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem trace_sl2InclusionDifferential
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    Matrix.trace (sl2InclusionDifferential v) = 0 := by
  rw [sl2InclusionDifferential_apply]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The actual inclusion differential, restricted to the trace-zero matrices, is a real linear isomorphism.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
def sl2TangentLinearEquiv :
    GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2) ≃ₗ[ℝ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ where
  toFun v := ⟨sl2InclusionDifferential v, trace_sl2InclusionDifferential v⟩
  invFun X := (X.val 0 0, X.val 1 0, X.val 0 1 + X.val 1 0)
  left_inv v := by simp [sl2InclusionDifferential_apply]
  right_inv X := by
    have htr : X.val 0 0 + X.val 1 1 = 0 := by
      have ht := X.property
      change Matrix.trace X.val = 0 at ht
      simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using ht
    apply Subtype.ext
    change sl2InclusionDifferential (X.val 0 0, X.val 1 0, X.val 0 1 + X.val 1 0) = X.val
    rw [sl2InclusionDifferential_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linarith
  map_add' v w := Subtype.ext (map_add sl2InclusionDifferential v w)
  map_smul' c v := Subtype.ext (map_smul sl2InclusionDifferential c v)

/-- The tangent-space identification is literally the actual inclusion differential.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLinearEquiv_apply
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    (sl2TangentLinearEquiv v).val = sl2InclusionDifferential v := rfl

/-- The inverse of the actual tangent-space identification has the displayed matrix-entry formula.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLinearEquiv_symm_apply (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2TangentLinearEquiv.symm X = (X.val 0 0, X.val 1 0, X.val 0 1 + X.val 1 0) := rfl

/-- The original matrix inclusion is smooth for the constructed special-linear manifold.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem contMDiff_sl2Inclusion :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (fun g : RealCoveringGroup.RealSL 2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) := by
  exact contMDiff_pi_space.mpr (fun i => contMDiff_pi_space.mpr (contMDiff_sl2Entry i))

/-- Differentiating a coefficient of the original matrix inclusion at the
identity gives the corresponding coefficient of the matrix tangent.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem mfderiv_sl2Entry_one (i j : Fin 2)
    (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun g : RealCoveringGroup.RealSL 2 ↦ g.val i j) 1 X = sl2InclusionDifferential X i j := by
  let M := Matrix (Fin 2) (Fin 2) ℝ
  let f := fun g : RealCoveringGroup.RealSL 2 ↦ (g : M)
  let L : M →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hLsm : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ L := L.contDiff.contMDiff
  have hL : MDifferentiableAt 𝓘(ℝ, M) 𝓘(ℝ, ℝ) L (f 1) := hLsm.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, M) f 1 :=
    contMDiff_sl2Inclusion.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, M)) (I'' := 𝓘(ℝ, ℝ))
    (1 : RealCoveringGroup.RealSL 2) hL hf X
  change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
    (fun g : RealCoveringGroup.RealSL 2 ↦ g.val i j) 1 X =
      mfderiv 𝓘(ℝ, M) 𝓘(ℝ, ℝ) L (f 1) (sl2InclusionDifferential X) at h
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- The actual derivative of the original matrix rotation corresponds to the existing standard compact generator.

Blueprint: unitary_shimura.sl2_tangent_matrix
-/
theorem sl2TangentLinearEquiv_rotation_generator :
    sl2TangentLinearEquiv (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Rotation 0 1) =
      sl2CompactGenerator := by
  apply Subtype.ext
  change sl2InclusionDifferential _ = _
  unfold sl2InclusionDifferential
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (f := sl2Rotation)
    (g := fun g : RealCoveringGroup.RealSL 2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (contMDiff_sl2Inclusion.mdifferentiableAt (by simp))
    (contMDiff_sl2Rotation.mdifferentiableAt (by simp)) 1
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
    (fun t => (sl2Rotation t : Matrix (Fin 2) (Fin 2) ℝ)) 0) 1 = _ at h
  erw [mfderiv_eq_fderiv, sl2Rotation_hasDerivAt_zero.hasFDerivAt.fderiv] at h
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ sl2CompactGenerator.val) 1 =
      sl2CompactGenerator.val := by
    change (1 : ℝ) • sl2CompactGenerator.val = sl2CompactGenerator.val
    exact one_smul _ _
  have h' := h.symm.trans hspan
  erw [sl2Rotation_zero] at h'
  exact h'

end Langlands.RealCoveringGroups
