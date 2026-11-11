import LanglandsLean.AlgebraicGeometry.Examples.GLn
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme

/-!
# Hopf structure on the original general linear coordinate ring

The home node is `affine_group_schemes.affine_general_linear_hopf`, in
`AlgebraicGroups.AffineGroupSchemes`. The existing determinant localization,
scheme, and structural morphism are retained. The complete matrix Hopf
structure is reused from the pinned and checked TauCeti construction.

## Conversion glossary

`GLn.coordRing R n` is definitionally the determinant localization used by
`TauCeti.GeneralLinear.hopfAlgebra`. The group object is Mathlib's existing
`instGrpObjSpecAsOverSpec` on that same ring. Its explicitly bundled ring
arguments resolve the existing CommRingCat inference boundary. Both the
underlying over-object and the complete group object agree definitionally
with the reused general linear group scheme. No new point carrier, scheme,
coordinate ring, or group law is defined.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
universe u
namespace Langlands.AlgebraicGeometry.Examples

variable (R : CommRingCat.{u}) (n : ℕ)

/-- The original determinant-localization coordinate ring has the standard matrix Hopf structure.

Blueprint: affine_group_schemes.affine_general_linear_hopf
-/
instance GLn.hopfAlgebra : HopfAlgebra R (GLn.coordRing R n) :=
  TauCeti.GeneralLinear.hopfAlgebra R n

/-- The original general linear scheme over the original affine base is a group object for the standard matrix Hopf structure.

Blueprint: affine_group_schemes.affine_general_linear_hopf
-/
instance GLn.grpObj : GrpObj (GLn.over R n) := by
  letI : HopfAlgebra R (GLn.coordRing R n) := GLn.hopfAlgebra R n
  change GrpObj ((Spec (.of (GLn.coordRing R n))).asOver (Spec R))
  exact AlgebraicGeometry.instGrpObjSpecAsOverSpec (R := R)
    (A := CommRingCat.of (GLn.coordRing R n))

/-- The reused general linear scheme has exactly the original underlying over-object.

Blueprint: affine_group_schemes.affine_general_linear_hopf
-/
theorem GLn.over_eq_reusedGeneralLinear :
    (TauCeti.GeneralLinear.groupScheme R n).X = GLn.over R n := rfl

/-- The complete reused general linear group object is the original general linear over-object with its standard Hopf group structure.

Blueprint: affine_group_schemes.affine_general_linear_hopf
-/
theorem GLn.groupObject_eq_reusedGeneralLinear :
    Grp.mk (GLn.over R n) = TauCeti.GeneralLinear.groupScheme R n := rfl

end Langlands.AlgebraicGeometry.Examples
