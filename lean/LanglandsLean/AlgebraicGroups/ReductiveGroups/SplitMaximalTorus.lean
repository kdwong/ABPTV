import LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Minimal

/-!
# Geometrically maximal tori and split maximal tori

A geometric maximal torus is a closed subgroup whose actual base change
to the specified algebraic closure is maximal among closed torus
subgroups there. Over that algebraically closed field, a torus is a
split torus. The subgroup order and base change are the existing
`Subobject` order and pullback functor on group objects.

Having a split maximal torus requires the original subgroup to be split
over the ground field. It is not maximality among ground-field split
tori. No reductivity or almost-simplicity hypothesis is included in this
existence property; these remain separate ambient conditions.

## Knowledge base

The home node is `reductive_groups.split_maximal_torus_definition`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori

universe u

namespace Langlands.ReductiveGroups

variable (k : Type u) [Field k]

/-- A split torus subgroup is a closed subgroup that is a split torus
with its actual subgroup-scheme group law.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
def IsSplitTorusSubgroup (A : Grp (Over (Spec (CommRingCat.of.{u} k) : Scheme.{u})))
    (P : Subobject A) : Prop :=
  IsClosedSubgroupScheme A P ∧ IsSplitTorus k (P : Grp (Over (Spec (.of k))))

variable (K : Type u) [Field K] [Algebra k K]

/-- A geometric maximal torus is a closed subgroup whose actual base change
is maximal among all closed torus subgroups over the specified algebraic
closure. Every torus over that algebraically closed field is split.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
def IsGeometricMaximalTorus [IsAlgClosure k K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) (P : Subobject A) : Prop :=
  IsClosedSubgroupScheme A P ∧
    Maximal (IsSplitTorusSubgroup K
      (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp).obj A))
      (baseChangeSubgroup (Spec.map (CommRingCat.ofHom (algebraMap k K))) A P)

/-- Having a split maximal torus means that a geometrically maximal
closed torus subgroup is already split over the ground field.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
def HasSplitMaximalTorus [IsAlgClosure k K]
    (A : Grp (Over (Spec (CommRingCat.of.{u} k)))) : Prop :=
  ∃ P : Subobject A, IsSplitTorus k (P : Grp (Over (Spec (.of k)))) ∧
    IsGeometricMaximalTorus k K A P

/-- The subgroup of a geometric maximal torus is a torus split by the
specified algebraic closure, on the actual base-changed group object.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
theorem IsGeometricMaximalTorus.isTorusSplitBy [IsAlgClosure k K]
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {P : Subobject A}
    (hP : IsGeometricMaximalTorus k K A P) :
    IsTorusSplitBy k K (P : Grp (Over (Spec (.of k)))) := by
  exact IsSplitTorus.of_iso K
    (baseChangeSubgroupIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) A P).symm
    hP.2.1.2

/-- If the geometric maximal torus is contained in another geometric
torus after base change, their actual base-changed subobjects are equal.

Blueprint: reductive_groups.split_maximal_torus_definition
-/
theorem IsGeometricMaximalTorus.baseChange_eq_of_le [IsAlgClosure k K]
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {P : Subobject A}
    (hP : IsGeometricMaximalTorus k K A P)
    {Q : Subobject
      (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp).obj A)}
    (hQ : IsSplitTorusSubgroup K
      (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapGrp).obj A)
      Q)
    (hPQ : baseChangeSubgroup (Spec.map (CommRingCat.ofHom (algebraMap k K))) A P ≤ Q) :
    baseChangeSubgroup (Spec.map (CommRingCat.ofHom (algebraMap k K))) A P = Q := by
  exact le_antisymm hPQ (hP.2.2 hQ hPQ)

end Langlands.ReductiveGroups
