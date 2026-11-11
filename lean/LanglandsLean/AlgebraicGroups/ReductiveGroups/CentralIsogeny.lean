import LanglandsLean.AlgebraicGeometry.IsAlgebraicGroup
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Central isogenies on the existing group schemes

The home node is `reductive_groups.central_isogeny_definition`, in
`AlgebraicGroups.ReductiveGroups`. Every scheme and group-object structure
is the existing project object. Kernels and centers are the existing group
constructions on the functor of points, evaluated on every test scheme.

No new group-scheme carrier is introduced. Algebraic simple connectedness
below concerns central isogenies; it is independent of topological simple
connectedness of real points.
-/

open AlgebraicGeometry CategoryTheory Scheme Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.ReductiveGroups

variable {S G H : Scheme.{u}} [G.Over S] [H.Over S]
  [GrpObj (Scheme.asOver G S)] [GrpObj (Scheme.asOver H S)]

/-- A group-scheme homomorphism has central kernel when its kernel is central
on the group of points for every test scheme.

Blueprint: reductive_groups.central_isogeny_definition
-/
def HasCentralKernel (f : G ⟶ H) [f.IsOver S] [IsMonHom (f.asOver S)] : Prop :=
  ∀ T : Over S,
    (((yonedaGrp.map (Grp.homMk (A := Grp.mk (Scheme.asOver G S))
      (B := Grp.mk (Scheme.asOver H S)) (f.asOver S))).app (op T)).hom).ker ≤
      Subgroup.center (T ⟶ Scheme.asOver G S)

/-- A central isogeny is a finite faithfully flat group-scheme homomorphism
whose kernel is central on all test-scheme point groups.

Blueprint: reductive_groups.central_isogeny_definition
-/
def IsCentralIsogeny (f : G ⟶ H) [f.IsOver S] [IsMonHom (f.asOver S)] : Prop :=
  IsFinite f ∧ Flat f ∧ Surjective f ∧ HasCentralKernel (S := S) f

section SimplyConnected

variable (k : Type u) [Field k]

/-- Every central isogeny onto the given algebraic group from a smooth
geometrically connected algebraic group is an isomorphism. For semisimple
groups this is the algebraic simple-connectedness condition.

Blueprint: reductive_groups.central_isogeny_definition
-/
def IsAlgebraicallySimplyConnected (G : Scheme.{u})
    [G.Over (Spec (CommRingCat.of k))]
    [Langlands.AlgebraicGeometry.IsAlgebraicGroup G (Spec (CommRingCat.of k))]
    [Smooth (G ↘ Spec (CommRingCat.of k))]
    [GeometricallyConnected (G ↘ Spec (CommRingCat.of k))] : Prop :=
  ∀ (H : Scheme.{u}) [H.Over (Spec (CommRingCat.of k))]
    [Langlands.AlgebraicGeometry.IsAlgebraicGroup H (Spec (CommRingCat.of k))]
    [Smooth (H ↘ Spec (CommRingCat.of k))]
    [GeometricallyConnected (H ↘ Spec (CommRingCat.of k))]
    (f : H ⟶ G) [f.IsOver (Spec (CommRingCat.of k))]
    [IsMonHom (f.asOver (Spec (CommRingCat.of k)))],
    IsCentralIsogeny (S := Spec (CommRingCat.of k)) f → IsIso f

end SimplyConnected

end Langlands.ReductiveGroups
