import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLeviRetraction
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The two coordinate factors of the actual matrix Levi -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

/-- The cocharacter has weight one on the first block and zero on the second.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
def typeATwoBlockWeights (e : J ≃ A ⊕ D) (j : J) : ℤ :=
  (e j).elim (fun _ ↦ 1) (fun _ ↦ 0)

private def twoBlockDiagonal : Matrix A A ℝ × Matrix D D ℝ →+* Matrix (A ⊕ D) (A ⊕ D) ℝ where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_add' x y := by
    ext i j
    cases i <;> cases j <;> simp
  map_mul' x y := by
    rw [Matrix.fromBlocks_multiply]
    simp

private def twoBlockGeneralLinear (e : J ≃ A ⊕ D) :
    GL A ℝ × GL D ℝ →* GL J ℝ :=
  (Units.map ((Matrix.reindexRingEquiv ℝ e.symm).toRingHom.comp
    (twoBlockDiagonal (A := A) (D := D))).toMonoidHom).comp MulEquiv.prodUnits.symm.toMonoidHom

private theorem twoBlockGeneralLinear_submatrix (e : J ≃ A ⊕ D)
    (x : GL A ℝ × GL D ℝ) :
    ((twoBlockGeneralLinear e x : Matrix J J ℝ).submatrix e.symm e.symm) =
      Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ) := by
  ext i j
  change Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ)
    (e (e.symm i)) (e (e.symm j)) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]

private def twoBlockGeneralLinearToLevi (e : J ≃ A ⊕ D) :
    GL A ℝ × GL D ℝ →* typeAParabolicLeviSubgroup (typeATwoBlockWeights e) :=
  (twoBlockGeneralLinear e).codRestrict _ fun x ↦ by
    let m := typeATwoBlockWeights e
    let g := twoBlockGeneralLinear e x
    change (g : Matrix J J ℝ).BlockTriangular (fun i ↦ -m i) ∧
      (g : Matrix J J ℝ).BlockTriangular (fun i ↦ -(-m i))
    have hz (i j : J) (hij : m i ≠ m j) : (g : Matrix J J ℝ) i j = 0 := by
      change Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ) (e i) (e j) = 0
      cases hi : e i <;> cases hj : e j <;>
        simp_all [m, typeATwoBlockWeights]
    exact ⟨fun i j h ↦ hz i j (fun he ↦ (lt_irrefl _) (by simpa only [he] using h)),
      fun i j h ↦ hz i j (fun he ↦ (lt_irrefl _) (by simpa only [he] using h))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual block diagonal construction identifies the product of the
two general linear groups with the given matrix Levi subgroup.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
def typeATwoBlockLeviMulEquiv (e : J ≃ A ⊕ D) :
    GL A ℝ × GL D ℝ ≃* typeAParabolicLeviSubgroup (typeATwoBlockWeights e) := by
  let q := twoBlockGeneralLinearToLevi e
  refine MulEquiv.ofBijective q ⟨?_, ?_⟩
  · intro x y h
    have hM : (twoBlockGeneralLinear e x : Matrix J J ℝ) =
        (twoBlockGeneralLinear e y : Matrix J J ℝ) :=
      congrArg (fun g : typeAParabolicLeviSubgroup (typeATwoBlockWeights e) ↦ g.val.val) h
    have he := congrArg (fun M : Matrix J J ℝ ↦ M.submatrix e.symm e.symm) hM
    rw [twoBlockGeneralLinear_submatrix, twoBlockGeneralLinear_submatrix] at he
    exact Prod.ext (Units.ext (by simpa using congrArg Matrix.toBlocks₁₁ he))
      (Units.ext (by simpa using congrArg Matrix.toBlocks₂₂ he))
  · intro g
    let M : Matrix (A ⊕ D) (A ⊕ D) ℝ := (g.val : Matrix J J ℝ).submatrix e.symm e.symm
    have htri := g.property
    change g.val.val.BlockTriangular (fun i ↦ -typeATwoBlockWeights e i) ∧
      g.val.val.BlockTriangular (fun i ↦ -(-typeATwoBlockWeights e i)) at htri
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i j
      change g.val.val (e.symm (.inl i)) (e.symm (.inr j)) = 0
      exact htri.2 (by simp [typeATwoBlockWeights])
    have h21 : M.toBlocks₂₁ = 0 := by
      ext i j
      change g.val.val (e.symm (.inr i)) (e.symm (.inl j)) = 0
      exact htri.1 (by simp [typeATwoBlockWeights])
    have hM : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
      rw [← h12, ← h21, Matrix.fromBlocks_toBlocks]
    have hunit : IsUnit M := g.val.isUnit.map (Matrix.reindexRingEquiv ℝ e)
    rw [← hM] at hunit
    obtain ⟨ha, hd⟩ := Matrix.isUnit_fromBlocks_zero₂₁.mp hunit
    refine ⟨(ha.unit, hd.unit), Subtype.ext (Units.ext ?_)⟩
    change (twoBlockGeneralLinear e (ha.unit, hd.unit) : Matrix J J ℝ) = g.val.val
    apply (Matrix.reindexRingEquiv ℝ e).injective
    change ((twoBlockGeneralLinear e (ha.unit, hd.unit) : Matrix J J ℝ).submatrix e.symm e.symm) = M
    rw [twoBlockGeneralLinear_submatrix]
    exact (congrArg₂ (fun a d ↦ Matrix.fromBlocks a 0 0 d) ha.unit_spec hd.unit_spec).trans hM

/-- The two block submatrices of the comparison are the original two
general linear factors.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
theorem typeATwoBlockLeviMulEquiv_submatrix (e : J ≃ A ⊕ D)
    (x : GL A ℝ × GL D ℝ) :
    (((typeATwoBlockLeviMulEquiv e x).val : Matrix J J ℝ).submatrix e.symm e.symm) =
      Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ) :=
  twoBlockGeneralLinear_submatrix e x

/-- The two factors of an orthogonal element of the matrix Levi are
exactly the orthogonal elements of the two general linear factors.

Blueprint: unitary_shimura.type_a_two_block_levi
-/
theorem typeATwoBlockLeviMulEquiv_mem_orthogonal_iff (e : J ≃ A ⊕ D)
    (x : GL A ℝ × GL D ℝ) :
    (typeATwoBlockLeviMulEquiv e x).val ∈ typeAGeneralLinearOrthogonalSubgroup J ↔
      x.1 ∈ typeAGeneralLinearOrthogonalSubgroup A ∧
        x.2 ∈ typeAGeneralLinearOrthogonalSubgroup D := by
  rw [mem_typeAGeneralLinearOrthogonalSubgroup, mem_typeAGeneralLinearOrthogonalSubgroup,
    mem_typeAGeneralLinearOrthogonalSubgroup, Matrix.mem_orthogonalGroup_iff,
    Matrix.mem_orthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  let X : Matrix J J ℝ := ((typeATwoBlockLeviMulEquiv e x).val : Matrix J J ℝ)
  let Y := X.submatrix e.symm e.symm
  have hX : X * Xᵀ = 1 ↔ (X * Xᵀ).submatrix e.symm e.symm =
      (1 : Matrix J J ℝ).submatrix e.symm e.symm :=
    (Matrix.reindexRingEquiv ℝ e).injective.eq_iff.symm
  change X * Xᵀ = 1 ↔ _
  rw [hX, ← Matrix.submatrix_mul_equiv X Xᵀ e.symm e.symm e.symm, Matrix.submatrix_one_equiv]
  change Y * Yᵀ = 1 ↔ _
  have hY : Y = Matrix.fromBlocks (x.1 : Matrix A A ℝ) 0 0 (x.2 : Matrix D D ℝ) :=
    typeATwoBlockLeviMulEquiv_submatrix e x
  rw [hY, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [← (show Matrix.fromBlocks (1 : Matrix A A ℝ) 0 0 (1 : Matrix D D ℝ) =
      (1 : Matrix (A ⊕ D) (A ⊕ D) ℝ) from Matrix.fromBlocks_one), Matrix.fromBlocks_inj]
  simp

end Langlands.RealCoveringGroups
