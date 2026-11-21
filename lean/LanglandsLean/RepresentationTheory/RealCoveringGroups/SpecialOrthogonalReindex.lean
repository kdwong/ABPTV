import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! Reindexing of the special orthogonal group and its plane rotations. -/

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

private theorem submatrix_mem_specialOrthogonal (e : A ≃ B)
    (g : Matrix.specialOrthogonalGroup A ℝ) :
    g.val.submatrix e.symm e.symm ∈ Matrix.specialOrthogonalGroup B ℝ := by
  obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff B ℝ).mpr
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      (Matrix.mem_orthogonalGroup_iff A ℝ).mp ho, Matrix.submatrix_one_equiv]
  · exact (Matrix.det_submatrix_equiv_self e.symm g.val).trans hd

/-- Reindex the orthonormal coordinate basis by a bijection. -/
def specialOrthogonalReindex (e : A ≃ B) :
    Matrix.specialOrthogonalGroup A ℝ ≃ₜ* Matrix.specialOrthogonalGroup B ℝ where
  toFun g := ⟨g.val.submatrix e.symm e.symm, submatrix_mem_specialOrthogonal e g⟩
  invFun g := ⟨g.val.submatrix e e, submatrix_mem_specialOrthogonal e.symm g⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.submatrix]
  right_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.submatrix]
  map_mul' x y := Subtype.ext (Matrix.submatrix_mul_equiv x.val y.val e.symm e.symm e.symm).symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun g : Matrix.specialOrthogonalGroup A ℝ ↦
      g.val.submatrix e.symm e.symm)
    apply continuous_matrix
    intro i j
    exact (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun g : Matrix.specialOrthogonalGroup B ℝ ↦ g.val.submatrix e e)
    apply continuous_matrix
    intro i j
    exact (continuous_apply (e j)).comp ((continuous_apply (e i)).comp continuous_subtype_val)

/-- Coordinate relabelling preserves the parameter of a plane rotation. -/
theorem specialOrthogonalReindex_planeRotation (e : A ≃ B) (d : Fin 2 ⊕ D ≃ A) (t : ℝ) :
    specialOrthogonalReindex e (typeACompactPlaneRotation d t) =
      typeACompactPlaneRotation (d.trans e) t := by
  apply Subtype.ext
  change (typeACompactPlaneRotation d t).val.submatrix e.symm e.symm =
    (typeACompactPlaneRotation (d.trans e) t).val
  rw [typeACompactPlaneRotation_matrix, typeACompactPlaneRotation_matrix]
  rfl

/-- Reindex the coordinates complementary to a prescribed plane. -/
theorem typeACompactPlaneRotation_reindex_complement {D' : Type*} [Fintype D'] [DecidableEq D']
    (b : D' ≃ D) (d : Fin 2 ⊕ D ≃ A) (t : ℝ) :
    typeACompactPlaneRotation ((Equiv.sumCongr (Equiv.refl (Fin 2)) b).trans d) t =
      typeACompactPlaneRotation d t := by
  apply Subtype.ext
  rw [typeACompactPlaneRotation_matrix, typeACompactPlaneRotation_matrix]
  ext i j
  cases hi : d.symm i <;> cases hj : d.symm j <;>
    simp [Matrix.submatrix, hi, hj, Matrix.one_apply]

end Langlands.RealCoveringGroups
