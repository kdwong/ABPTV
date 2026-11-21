import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticAffineChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The smooth symplectic open chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.GeneralLinear

namespace Langlands.ClassicalAndExceptionalGroups

universe u

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The open subscheme where the determinant of the upper-left block is invertible. -/
def symplecticBlockOpen : ((symplecticGroupScheme R r).X.left : Scheme.{u}).Opens :=
  PrimeSpectrum.basicOpen (symplecticUpperLeftDeterminant R r)

/-- The symplectic block open is the spectrum of the polynomial parameter algebra.

Blueprint: classical_and_exceptional_groups.symplectic_affine_chart
-/
def symplecticBlockOpenIso :
    (symplecticBlockOpen R r).toScheme ≅
      Spec (CommRingCat.of.{u} (symplecticBlockParameterAlgebra R r)) :=
  basicOpenIsoSpecAway (R := CommRingCat.of (symplecticCoordinateAlgebra R r))
    (symplecticUpperLeftDeterminant R r) ≪≫
    Scheme.Spec.mapIso (symplecticBlockChartAlgEquiv R r).symm.toRingEquiv.toCommRingCatIso.op

private theorem symplecticBlockParameterAlgebra_smooth :
    Algebra.Smooth R (symplecticBlockParameterAlgebra R r) := by
  let T := MvPolynomial (Fin r × Fin r) R
  let L := coordinateHopfAlgebra R r
  let : Algebra.Smooth R T := ⟨inferInstance, inferInstance⟩
  let : Algebra.Smooth T (CoordinateRing R r) :=
    Algebra.Smooth.of_isLocalization_Away (Matrix.det (Matrix.mvPolynomialX (Fin r) (Fin r) R))
  let : Algebra.Smooth R (CoordinateRing R r) := Algebra.Smooth.comp R T (CoordinateRing R r)
  let : Algebra.Smooth R L := Algebra.Smooth.of_equiv (coordinateHopfAlgebraAlgEquiv R r)
  let : Finite (SymmetricEntryIndex r) :=
    inferInstanceAs (Finite {p : Fin r × Fin r // p.1 ≤ p.2})
  let : Algebra.Smooth L (symplecticBlockParameterAlgebra R r) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R L (symplecticBlockParameterAlgebra R r)

/-- The structure morphism of the open chart is smooth over the base ring.

Blueprint: classical_and_exceptional_groups.symplectic_affine_chart
-/
theorem symplecticBlockOpen_smooth :
    Smooth ((symplecticBlockOpen R r).ι ≫ (symplecticGroupScheme R r).X.hom) := by
  let A := (symplecticCoordinateAlgebra R r : Type u)
  let B := symplecticBlockChartAlgebra R r
  let d : A := symplecticUpperLeftDeterminant R r
  have hstructure : (symplecticGroupScheme R r).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    change eqToHom (rfl : Spec (CommRingCat.of A) = Spec (CommRingCat.of A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    simp only [eqToHom_refl, Category.id_comp]
  rw [hstructure]
  change Smooth (Scheme.Opens.ι (X := Spec (CommRingCat.of A)) (PrimeSpectrum.basicOpen d) ≫ _)
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) d, Category.assoc]
  apply HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth)
    (basicOpenIsoSpecAway (R := CommRingCat.of A) d).hom
  rw [← Spec.map_comp]
  change Smooth (Spec.map (CommRingCat.ofHom ((algebraMap A B).comp (algebraMap R A))))
  rw [← IsScalarTower.algebraMap_eq R A B, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap R B).Smooth
  rw [RingHom.smooth_algebraMap]
  let := symplecticBlockParameterAlgebra_smooth R r
  exact Algebra.Smooth.of_equiv (symplecticBlockChartAlgEquiv R r).symm

end Langlands.ClassicalAndExceptionalGroups
