import LanglandsLean.AlgebraicGroups.ReductiveGroups.CentralIsogeny
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus
import LanglandsLean.AlgebraicGeometry.RealPoints
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The split simply connected almost-simple real algebraic group

The home node is `unitary_shimura.split_real_group_definition`, in
`RepresentationTheory.RealCoveringGroups`. All three predicates apply to
the same real scheme and its original group law. The complexification is
the actual categorical pullback. No new algebraic group or point carrier
is introduced, and no manifold structure is inferred from topology alone.
-/

open AlgebraicGeometry CategoryTheory Scheme
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

open Langlands.ReductiveGroups

local instance splitRealGroupIsAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Scheme) [G.Over (Spec (CommRingCat.of ℝ))]
  [Langlands.AlgebraicGeometry.IsAlgebraicGroup G (Spec (CommRingCat.of ℝ))]
  [Smooth (G ↘ Spec (CommRingCat.of ℝ))]
  [GeometricallyConnected (G ↘ Spec (CommRingCat.of ℝ))]

/-- The given smooth geometrically connected real algebraic group is
geometrically almost simple, algebraically simply connected, and has a
split geometrically maximal torus over the actual real-to-complex extension.

Blueprint: unitary_shimura.split_real_group_definition
-/
def IsSplitSimplyConnectedAlmostSimpleRealGroup : Prop :=
  IsGeometricallyAlmostSimple ℝ ℂ (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ)))) ∧
    IsAlgebraicallySimplyConnected ℝ G ∧
    HasSplitMaximalTorus ℝ ℂ (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ))))

/-- The complexification of the given real group is geometrically almost simple.

Blueprint: unitary_shimura.split_real_group_definition
-/
theorem IsSplitSimplyConnectedAlmostSimpleRealGroup.isGeometricallyAlmostSimple
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G) :
    IsGeometricallyAlmostSimple ℝ ℂ (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ)))) :=
  hG.1

/-- Algebraic simple connectedness concerns the given scheme and group law.

Blueprint: unitary_shimura.split_real_group_definition
-/
theorem IsSplitSimplyConnectedAlmostSimpleRealGroup.isAlgebraicallySimplyConnected
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G) :
    IsAlgebraicallySimplyConnected ℝ G := hG.2.1

/-- The split torus is geometrically maximal in the actual complexification.

Blueprint: unitary_shimura.split_real_group_definition
-/
theorem IsSplitSimplyConnectedAlmostSimpleRealGroup.hasSplitMaximalTorus
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G) :
    HasSplitMaximalTorus ℝ ℂ (Grp.mk (G.asOver (Spec (CommRingCat.of ℝ)))) := hG.2.2

end Langlands.RealCoveringGroups
