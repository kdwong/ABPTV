import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticAffineChart

/-! # Scalar extension of the symplectic coordinate algebra -/

noncomputable section

open Matrix AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Langlands.ClassicalAndExceptionalGroups

universe u

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] (r : ℕ)

local notation "S₀" => symplecticCoordinateAlgebra R r
local notation "S₁" => symplecticCoordinateAlgebra T r
local notation "ST" => T ⊗[R] ↥S₀

private def symplecticBaseChangeInclude : S₀ →ₐ[R] ST :=
  Algebra.TensorProduct.includeRight

private def symplecticBaseChangeForward : ST →ₐ[T] S₁ := by
  let : Algebra R S₁ := ((algebraMap T S₁).comp (algebraMap R T)).toAlgebra
  let : IsScalarTower R T S₁ := IsScalarTower.of_algebraMap_eq' rfl
  exact AlgHom.liftEquiv R T S₀ S₁
    (symplecticEval R r (symplecticGenericBlockMatrix T r) (symplecticGenericBlockMatrix_mem T r))

private def symplecticBaseChangeBackward : S₁ →ₐ[T] ST :=
  symplecticEval T r
    ((symplecticGenericBlockMatrix R r).map (symplecticBaseChangeInclude R T r))
    (SymplecticGroup.map_mem (symplecticGenericBlockMatrix_mem R r)
      (symplecticBaseChangeInclude R T r).toRingHom)

private theorem symplecticBaseChangeForward_matrix :
    ((symplecticGenericBlockMatrix R r).map (symplecticBaseChangeInclude R T r)).map
      (symplecticBaseChangeForward R T r) = symplecticGenericBlockMatrix T r := by
  let : Algebra R S₁ := ((algebraMap T S₁).comp (algebraMap R T)).toAlgebra
  let : IsScalarTower R T S₁ := IsScalarTower.of_algebraMap_eq' rfl
  let f := symplecticEval R r (symplecticGenericBlockMatrix T r) (symplecticGenericBlockMatrix_mem T r)
  calc
    _ = (symplecticGenericBlockMatrix R r).map f := by
      apply Matrix.ext
      intro i j
      let x := symplecticGenericBlockMatrix R r i j
      change AlgHom.liftEquiv R T S₀ S₁ f (1 ⊗ₜ[R] x) = f x
      simp
    _ = _ := symplecticGenericBlockMatrix_map_eval R r _ _

private theorem symplecticBaseChangeBackward_matrix :
    (symplecticGenericBlockMatrix T r).map (symplecticBaseChangeBackward R T r) =
      (symplecticGenericBlockMatrix R r).map (symplecticBaseChangeInclude R T r) :=
  symplecticGenericBlockMatrix_map_eval T r _ _

/-- Extension of scalars for the actual symplectic coordinate algebra.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_base_change
-/
def symplecticCoordinateBaseChange : ST ≃ₐ[T] S₁ := by
  refine AlgEquiv.ofAlgHom (symplecticBaseChangeForward R T r)
    (symplecticBaseChangeBackward R T r) ?_ ?_
  · apply symplecticCoordinate_ext T r
    change ((symplecticGenericBlockMatrix T r).map (symplecticBaseChangeBackward R T r)).map
      (symplecticBaseChangeForward R T r) = symplecticGenericBlockMatrix T r
    rw [symplecticBaseChangeBackward_matrix, symplecticBaseChangeForward_matrix]
  · apply Algebra.TensorProduct.ext_ring (R := R)
    apply symplecticCoordinate_ext R r
    change (((symplecticGenericBlockMatrix R r).map (symplecticBaseChangeInclude R T r)).map
      (symplecticBaseChangeForward R T r)).map (symplecticBaseChangeBackward R T r) =
        (symplecticGenericBlockMatrix R r).map (symplecticBaseChangeInclude R T r)
    rw [symplecticBaseChangeForward_matrix, symplecticBaseChangeBackward_matrix]

/-- The coordinate algebra comparison sends the extended universal matrix to
the universal matrix over the new base. -/
theorem symplecticCoordinateBaseChange_matrix :
    ((symplecticGenericBlockMatrix R r).map (Algebra.TensorProduct.includeRight (R := R) (A := T))).map
      (symplecticCoordinateBaseChange R T r) = symplecticGenericBlockMatrix T r :=
  symplecticBaseChangeForward_matrix R T r

/-- The function defining the block chart is preserved by the coordinate
algebra comparison under extension of scalars. -/
theorem symplecticCoordinateBaseChange_upperLeftDeterminant :
    symplecticCoordinateBaseChange R T r
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (symplecticUpperLeftDeterminant R r)) =
        symplecticUpperLeftDeterminant T r := by
  let f := (symplecticCoordinateBaseChange R T r).toAlgHom
  let g := symplecticBaseChangeInclude R T r
  change f (g (symplecticGenericBlockMatrix R r).toBlocks₁₁.det) =
    (symplecticGenericBlockMatrix T r).toBlocks₁₁.det
  rw [AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  exact congrArg (fun m ↦ m.toBlocks₁₁.det) (symplecticCoordinateBaseChange_matrix R T r)

/-- Scalar extension of the underlying affine symplectic scheme.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_base_change
-/
def symplecticSchemeBaseChangeIso :
    pullback (symplecticGroupScheme R r).X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≅
        ((symplecticGroupScheme T r).X.left : Scheme.{u}) := by
  have hstructure : (symplecticGroupScheme R r).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R S₀)) := by
    let X := Spec (CommRingCat.of S₀)
    change eqToHom (rfl : X = X) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S₀)) = _
    simp only [eqToHom_refl, Category.id_comp]
  exact pullback.congrHom hstructure rfl ≪≫ pullbackSymmetry _ _ ≪≫
    pullbackSpecIso R T S₀ ≪≫
    Scheme.Spec.mapIso (symplecticCoordinateBaseChange R T r).symm.toRingEquiv.toCommRingCatIso.op

end Langlands.ClassicalAndExceptionalGroups
