import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.Embedding
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Faithful continuous matrix representations of the original real points

The home node is `affine_group_schemes.real_points_linear_representation`,
in `AlgebraicGroups.AffineGroupSchemes`. This is standard background
for the integration paragraph following ABPTV (4.3), p. 710.

## Conversion glossary

The original scheme, group object, `points ℝ G ℝ`, and opt-in
`realPointsTopology G` are retained. The existing Yoneda group functor
applied to the actual group-scheme morphism gives the map on points.
The target `TauCeti.GeneralLinear.groupScheme` is definitionally the
original `Examples.GLn.over` with its checked Hopf group structure.
The checked `schemePointsMulEquiv` identifies its actual points with
Mathlib's matrix general linear group. This identification agrees on
every regular coordinate with Mathlib's `Spec.mapMulEquiv`; it does
not replace the original point carrier or topology. The coordinate
comparison below is a helper for that explicit identification.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open scoped CategoryTheory.MonObj
namespace Langlands.AlgebraicGeometry

section MatrixHom

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] (n : ℕ)

local instance realPointMatrixSourceTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- The group homomorphism on the original real points induced by an actual morphism into the general linear group scheme.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
def generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n) :
    points ℝ G ℝ →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
  (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ).toMonoidHom.comp
    (((yonedaGrp.map f).app (op (specOver ℝ ℝ))).hom)

/-- A group-scheme closed immersion induces an injective homomorphism on the original real points.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem injective_generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] :
    Function.Injective (generalLinearRealPointHom G n f) := by
  intro p q hpq
  have h := (TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ).injective hpq
  change p ≫ f.hom.hom = q ≫ f.hom.hom at h
  apply Over.OverMorphism.ext
  apply (cancel_mono f.hom.hom.left).mp
  exact congrArg Over.Hom.left h

theorem generalLinear_point_coordinate_eq
    (p : (Spec (.of ℝ)).asOver (Spec (.of ℝ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℝ n).X)
    (a : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) :
    ((TauCeti.GeneralLinear.groupSchemePointMulEquiv n ℝ).symm p).ofConv a =
      ((Spec.mapMulEquiv (R := ℝ)
        (S := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) (T := ℝ)).symm p).ofConv a := by
  rfl

local instance generalLinearRealPointTargetOver :
    ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left).Over (Spec (.of ℝ)) :=
  ⟨(TauCeti.GeneralLinear.groupScheme ℝ n).X.hom⟩

local instance generalLinearRealPointTargetGrp :
    GrpObj (Scheme.asOver ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left) (Spec (.of ℝ))) :=
  (TauCeti.GeneralLinear.groupScheme ℝ n).grp

local instance generalLinearRealPointTargetTopology :
    TopologicalSpace (points ℝ ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left) ℝ) :=
  realPointsTopology _

/-- The actual matrix homomorphism on the original real points is continuous for the existing regular-function topology.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem continuous_generalLinearRealPointHom
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶
      TauCeti.GeneralLinear.groupScheme ℝ n) :
    Continuous (generalLinearRealPointHom G n f) := by
  let qh : points ℝ G ℝ → points ℝ ((TauCeti.GeneralLinear.groupScheme ℝ n).X.left) ℝ :=
    fun p => p ≫ f.hom.hom
  have hq : Continuous qh := continuous_realPoints_postcomp (G := G)
    (H := (TauCeti.GeneralLinear.groupScheme ℝ n).X.left) f.hom.hom
  have hc (a : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) :
      Continuous (fun p : points ℝ G ℝ =>
        ((TauCeti.GeneralLinear.groupSchemePointMulEquiv n ℝ).symm (qh p)).ofConv a) := by
    apply ((continuous_spec_coordinate
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) a).comp hq).congr
    intro p
    exact (generalLinear_point_coordinate_eq n (qh p) a).symm
  have hval : Continuous (fun p : points ℝ G ℝ =>
      (generalLinearRealPointHom G n f p : Matrix (Fin n) (Fin n) ℝ)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : points ℝ G ℝ =>
      TauCeti.GeneralLinear.schemePointsMulEquiv n ℝ (qh p) i j)
    apply (hc (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℝ n
      (TauCeti.GeneralLinear.coordinateRingMap ℝ n (MvPolynomial.X (i, j))))).congr
    intro p
    exact (TauCeti.GeneralLinear.schemePointsMulEquiv_apply n ℝ (qh p) i j).symm
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  apply (hval.comp (continuous_realPoints_inv (G := G))).congr
  intro p
  exact congrArg Units.val ((generalLinearRealPointHom G n f).map_inv p)

end MatrixHom

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup G (Spec (.of ℝ))]

local instance algebraicGroupMatrixSourceTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- Every original real algebraic group has a faithful continuous finite-dimensional matrix representation on its original real-point carrier.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem exists_faithful_continuous_matrixRepresentation :
    ∃ (n : ℕ) (R : points ℝ G ℝ →* Matrix.GeneralLinearGroup (Fin n) ℝ),
      Function.Injective R ∧ Continuous R := by
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  exact ⟨n, generalLinearRealPointHom G n f,
    @injective_generalLinearRealPointHom G _ _ n f hf,
    continuous_generalLinearRealPointHom G n f⟩

end Langlands.AlgebraicGeometry
