import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalLieCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces

/-! # The diagonal Cartan of the full real matrix Lie algebra -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ

/-- The diagonal subalgebra of the full real matrix Lie algebra.

Blueprint: unitary_shimura.type_a_matrix_diagonal_cartan
-/
def typeAMatrixDiagonalCartan (J : Type*) [Fintype J] [DecidableEq J] :
    LieSubalgebra ℝ (Matrix J J ℝ) where
  carrier := {X | X.IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun t _ hX ↦ hX.smul t
  lie_mem' := fun hX hY ↦ (matrix_lie_eq_zero_of_isDiag hX hY).symm ▸ Matrix.isDiag_zero

/-- The bracket with a diagonal matrix is entrywise multiplication by
the differences of its diagonal entries.

Blueprint: unitary_shimura.type_a_matrix_diagonal_cartan
-/
theorem typeAMatrixDiagonal_bracket_entry (H : typeAMatrixDiagonalCartan J) (X : M) (i j : J) :
    ⁅(H : M), X⁆ i j = (H.val i i - H.val j j) * X i j := by
  let d := H.val.diag
  have hd : H.val = Matrix.diagonal d := (Matrix.IsDiag.diagonal_diag H.property).symm
  change (H.val * X - X * H.val) i j = _
  rw [hd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

/-- The transported coordinate matrix units diagonalize the adjoint
action of the diagonal Cartan over the reals.

Blueprint: unitary_shimura.type_a_matrix_diagonal_cartan
-/
theorem isTriangularizable_typeAMatrixDiagonalCartan_comap {V : Type*}
    [LieRing V] [LieAlgebra ℝ V] (D : V ≃ₗ⁅ℝ⁆ M) :
    IsTriangularizable ℝ ((typeAMatrixDiagonalCartan J).comap D.toLieHom) V := by
  let a := (typeAMatrixDiagonalCartan J).comap D.toLieHom
  refine ⟨fun H ↦ ?_⟩
  let h : typeAMatrixDiagonalCartan J := ⟨D H.val, H.property⟩
  let f := LieModule.toEnd ℝ a V H
  let b := (Matrix.stdBasis ℝ J J).map D.symm.toLinearEquiv
  change (⨆ t : ℝ, f.maxGenEigenspace t) = ⊤
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change D.symm (Matrix.stdBasis ℝ J J (i, j)) ∈ ⨆ t : ℝ, f.maxGenEigenspace t
  rw [Matrix.stdBasis_eq_single]
  apply le_iSup (fun t : ℝ ↦ f.maxGenEigenspace t) (h.val i i - h.val j j)
  apply Module.End.eigenspace_le_maxGenEigenspace
  apply Module.End.mem_eigenspace_iff.mpr
  apply D.injective
  let t : ℝ := h.val i i - h.val j j
  have hs : D (t • D.symm (Matrix.single i j 1)) = t • D (D.symm (Matrix.single i j 1)) :=
    map_smul D t _
  change D ⁅(H : V), D.symm (Matrix.single i j 1)⁆ =
    D (t • D.symm (Matrix.single i j 1))
  rw [D.map_lie, hs, D.apply_symm_apply]
  change ⁅(h : M), Matrix.single i j (1 : ℝ)⁆ = _
  rw [← h.property.diagonal_diag, matrixDiagonal_lie_single]
  rfl

/-- The diagonal Cartan acts triangularizably on the trace-zero matrices.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem isTriangularizable_typeADiagonalLieCartan : IsTriangularizable ℝ (typeADiagonalLieCartan (J := J)) (SpecialLinear.sl J ℝ) := by
  refine ⟨fun H ↦ ?_⟩
  let f := toEnd ℝ M M ((H : (SpecialLinear.sl J ℝ)) : M)
  have hstable (X : M) (hX : X ∈ ((SpecialLinear.sl J ℝ)).toSubmodule) : f X ∈ ((SpecialLinear.sl J ℝ)).toSubmodule :=
    ((SpecialLinear.sl J ℝ)).lie_mem (H : (SpecialLinear.sl J ℝ)).property hX
  let E : M ≃ₗ⁅ℝ⁆ M := LieEquiv.refl
  let d := (typeAMatrixDiagonalCartan J).comap E.toLieHom
  let h : d := ⟨((H : (SpecialLinear.sl J ℝ)) : M), H.property⟩
  let : IsTriangularizable ℝ d M := isTriangularizable_typeAMatrixDiagonalCartan_comap E
  have hspan := IsTriangularizable.maxGenEigenspace_eq_top (R := ℝ) («M» := M) h
  exact Module.End.genEigenspace_restrict_eq_top hstable hspan

end Langlands.RealCoveringGroups
