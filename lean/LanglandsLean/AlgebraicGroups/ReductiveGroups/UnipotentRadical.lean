import LanglandsLean.AlgebraicGeometry.Comodule
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Order.Bounds.Basic

/-!
# Unipotent algebraic groups and the unipotent radical

Following Milne, Sections 6.45--6.46 and Chapter 14(b), an affine algebraic
group is unipotent when every nonzero finite-dimensional rational
representation has a nonzero fixed vector. In the equivalent comodule
description written explicitly in Chapter 14(b), fixedness is the equation
`ρ(v) = v ⊗ 1`.

The comodules below use the actual global sections of the given group
scheme. The local affine instance follows from the existing affine
structure morphism. The Hopf structure, together with its inherited
algebra and coalgebra, is Mathlib's canonical construction in
`AlgebraicGeometry/Group/Affine.lean`. This construction
transports the given group object along `G.isoSpec.asOver`, pulls it back
through the fully faithful `algSpec`, and applies the categorical
Hopf-algebra equivalence. No coordinate algebra or coalgebra is supplied
as an independent argument.

The subgroup predicate retains actual closedness, smoothness, geometric
connectedness, and the original subgroup group law. The radical condition
is greatestness among those unipotent subgroup schemes that are normal
on every test scheme. It asserts no existence or base-change theorem.

## Knowledge base

The home node is `reductive_groups.unipotent_radical_definition`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.ReductiveGroups

variable (k : Type u) [Field k]

/-- An affine algebraic group is unipotent when every nonzero
finite-dimensional comodule over its actual coordinate Hopf algebra
contains a nonzero fixed vector.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsUnipotentAlgebraicGroup (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [IsAlgebraicGroup G (Spec (CommRingCat.of k))] : Prop := by
  let : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec (.of k))
  letI : HopfAlgebra k Γ(G, ⊤) :=
    AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
      (R := CommRingCat.of k) (G := G)
  exact ∀ (V : FGModuleCat.{u} k) (ρ : Comodule k Γ(G, ⊤) V),
    Nontrivial V → ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[k] (1 : Γ(G, ⊤))

/-- A smooth geometrically connected closed algebraic subgroup is
unipotent if its actual coordinate-Hopf comodules satisfy the
fixed-vector condition. The algebraic-group instance is constructed
from the given subobject's original group law.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsSmoothConnectedUnipotentSubgroup
    (A : Grp (Over (Spec (CommRingCat.of.{u} k) : Scheme.{u})))
    (P : Subobject A) : Prop :=
  ∃ hP : IsSmoothConnectedAlgebraicSubgroup A P,
    letI := hP.2.toIsAlgebraicGroup
    IsUnipotentAlgebraicGroup k (P : Grp (Over (Spec (.of k)))).X.left

/-- The unipotent-radical condition says that the given subobject is the
greatest smooth geometrically connected closed normal unipotent subgroup.
Normality concerns every test-scheme point group of the given ambient
group, not an ambient group containing it.

Blueprint: reductive_groups.unipotent_radical_definition
-/
def IsUnipotentRadical (A : Grp (Over (Spec (CommRingCat.of.{u} k))))
    (U : Subobject A) : Prop :=
  IsGreatest {P : Subobject A |
    IsSmoothConnectedUnipotentSubgroup k A P ∧ IsNormalSubgroupScheme A P} U

/-- A subgroup satisfying the radical condition has the stated
smoothness, geometric connectedness, closedness, and unipotence.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.isSmoothConnectedUnipotentSubgroup
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U : Subobject A}
    (hU : IsUnipotentRadical k A U) : IsSmoothConnectedUnipotentSubgroup k A U :=
  hU.1.1

/-- A subgroup satisfying the radical condition is normal on every
test-scheme point group of the specified ambient group.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.isNormal
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U : Subobject A}
    (hU : IsUnipotentRadical k A U) : IsNormalSubgroupScheme A U :=
  hU.1.2

/-- Every smooth geometrically connected closed normal unipotent
subgroup is contained in a subgroup satisfying the radical condition.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.le_of_candidate
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U P : Subobject A}
    (hU : IsUnipotentRadical k A U)
    (hP : IsSmoothConnectedUnipotentSubgroup k A P)
    (hPnormal : IsNormalSubgroupScheme A P) : P ≤ U :=
  hU.2 ⟨hP, hPnormal⟩

/-- The subgroup satisfying the unipotent-radical condition is unique.

Blueprint: reductive_groups.unipotent_radical_definition
-/
theorem IsUnipotentRadical.unique
    {A : Grp (Over (Spec (CommRingCat.of.{u} k)))} {U V : Subobject A}
    (hU : IsUnipotentRadical k A U) (hV : IsUnipotentRadical k A V) : U = V :=
  le_antisymm (hV.2 hU.1) (hU.2 hV.1)

end Langlands.ReductiveGroups
