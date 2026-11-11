import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import LanglandsLean.AlgebraicGeometry.Points
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Order.Minimal

/-!
# Geometric Borel subgroups and almost-simple algebraic groups

The home nodes are `reductive_groups.geometric_borel_definition` and
`reductive_groups.geometric_almost_simple_definition`, in
`AlgebraicGroups.ReductiveGroups`.

Every group is the existing `Grp (Over S)` object and every subgroup its
existing `Subobject`. Solvability follows Conrad's algebraically closed,
smooth affine algebraic convention and uses the existing solvability
predicate on the subgroup scheme's actual geometric point group.

## Conversion glossary

The canonical `OverClass.fromOver` instance retains the actual structure
morphism of each existing over-object. `toIsAlgebraicGroup` constructs the
project's existing aggregate from the existing group-object structure and
the actual structure-morphism properties.
The geometric definitions use the actual categorical pullback functor and
the actual base-changed inclusion. No independent geometric group or
subgroup is supplied. The chosen algebraic closure is explicit; independence
of that choice is not asserted here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.ReductiveGroups

open Langlands.AlgebraicGeometry

section AlgebraicallyClosed

variable {K : Type u} [Field K]

/-- Smooth geometrically connected affine algebraic groups, expressed on the
actual structure morphism of the given group object.

Blueprint: reductive_groups.geometric_borel_definition
-/
def IsSmoothConnectedAlgebraicGroup
    (A : Grp (Over (Spec (CommRingCat.of.{u} K) : Scheme.{u}))) : Prop :=
  Smooth A.X.hom ∧ IsAffineHom A.X.hom ∧
    LocallyOfFiniteType A.X.hom ∧ GeometricallyConnected A.X.hom

/-- The smooth algebraic condition supplies the existing project aggregate,
using the actual group-object law of the given over-object.

Blueprint: reductive_groups.geometric_borel_definition
-/
@[instance_reducible] def IsSmoothConnectedAlgebraicGroup.toIsAlgebraicGroup
    {A : Grp (Over (Spec (CommRingCat.of.{u} K)))} (hA : IsSmoothConnectedAlgebraicGroup A) :
    Langlands.AlgebraicGeometry.IsAlgebraicGroup A.X.left (Spec (CommRingCat.of.{u} K)) := by
  exact {
    toIsAffineGroupScheme := {
      toGrpObj := by
        change GrpObj A.X
        exact A.grp
      toIsAffineHom := hA.2.1 }
    toLocallyOfFiniteType := hA.2.2.1 }

/-- A closed smooth geometrically connected affine algebraic subgroup of the
given group scheme. Its carrier is the existing subobject.

Blueprint: reductive_groups.geometric_borel_definition
-/
def IsSmoothConnectedAlgebraicSubgroup
    (A : Grp (Over (Spec (CommRingCat.of.{u} K)))) (P : Subobject A) : Prop :=
  IsClosedSubgroupScheme A P ∧
    IsSmoothConnectedAlgebraicGroup (P : Grp (Over (Spec (CommRingCat.of.{u} K))))

/-- Smooth connected solvability over an algebraically closed field is ordinary
solvability of the actual point group, with all algebraic hypotheses retained.

Blueprint: reductive_groups.geometric_borel_definition
-/
def IsSmoothConnectedSolvableSubgroup [IsAlgClosed K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} K)))) (P : Subobject A) : Prop :=
  IsSmoothConnectedAlgebraicSubgroup A P ∧
    Group.IsSolvable (specOver K K ⟶ (P : Grp (Over (Spec (CommRingCat.of.{u} K)))).X)

/-- Within the smooth connected affine finite-type ambient scope, a Borel
subgroup is maximal among closed smooth connected solvable algebraic subgroups.

Blueprint: reductive_groups.geometric_borel_definition
-/
def IsBorelSubgroup [IsAlgClosed K] (A : Grp (Over (Spec (CommRingCat.of.{u} K))))
    (P : Subobject A) : Prop :=
  IsSmoothConnectedAlgebraicGroup A ∧ Maximal (IsSmoothConnectedSolvableSubgroup A) P

/-- Two comparable Borel subgroup schemes are equal.

Blueprint: reductive_groups.geometric_borel_definition
-/
theorem IsBorelSubgroup.eq_of_le [IsAlgClosed K] {A : Grp (Over (Spec (CommRingCat.of.{u} K)))}
    {P Q : Subobject A} (hP : IsBorelSubgroup A P) (hQ : IsBorelSubgroup A Q)
    (hPQ : P ≤ Q) : P = Q := by
  exact le_antisymm hPQ (hP.2.2 hQ.2.1 hPQ)

/-- Semisimplicity is triviality of every smooth connected solvable closed
normal subgroup scheme, together with the smooth connected algebraic scope.

Blueprint: reductive_groups.geometric_almost_simple_definition
-/
def IsSemisimpleAlgebraicGroup [IsAlgClosed K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} K)))) : Prop :=
  IsSmoothConnectedAlgebraicGroup A ∧
    ∀ P : Subobject A, IsSmoothConnectedSolvableSubgroup A P →
      IsNormalSubgroupScheme A P → P = ⊥

/-- Almost-simplicity retains semisimplicity and noncommutativity and excludes
proper nontrivial smooth connected closed normal subgroup schemes. It permits
finite central subgroups.

Blueprint: reductive_groups.geometric_almost_simple_definition
-/
def IsAlmostSimpleAlgebraicGroup [IsAlgClosed K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} K)))) : Prop :=
  IsSemisimpleAlgebraicGroup A ∧ ¬ IsCommMonObj A.X ∧
    ∀ P : Subobject A, IsSmoothConnectedAlgebraicSubgroup A P →
      IsNormalSubgroupScheme A P → P = ⊥ ∨ P = ⊤

/-- An almost-simple algebraic group has the semisimplicity property used in
the existing project convention.

Blueprint: reductive_groups.geometric_almost_simple_definition
-/
theorem IsAlmostSimpleAlgebraicGroup.isSemisimple [IsAlgClosed K]
    {A : Grp (Over (Spec (CommRingCat.of.{u} K)))} (hA : IsAlmostSimpleAlgebraicGroup A) :
    IsSemisimpleAlgebraicGroup A := hA.1

end AlgebraicallyClosed

section Geometric

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- A geometric Borel subgroup is a Borel subgroup after the actual base
change of the given subgroup inclusion to the specified algebraic closure.

Blueprint: reductive_groups.geometric_borel_definition
-/
def IsGeometricBorelSubgroup [IsAlgClosure k K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} k))))
    (P : Subobject A) : Prop := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  exact IsBorelSubgroup
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp).obj A)
    (baseChangeSubgroup (Spec.map (CommRingCat.ofHom (algebraMap k K))) A P)

/-- Geometric almost-simplicity is almost-simplicity of the actual categorical
base change to the specified algebraic closure.

Blueprint: reductive_groups.geometric_almost_simple_definition
-/
def IsGeometricallyAlmostSimple [IsAlgClosure k K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  exact IsAlmostSimpleAlgebraicGroup
    (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp).obj A)

end Geometric

end Langlands.ReductiveGroups
