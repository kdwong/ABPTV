import LanglandsLean.AlgebraicGeometry.IsAlgebraicGroup
import LanglandsLean.AlgebraicGeometry.GeneralLinearHopf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Faithful linear representations of algebraic groups (statement form)

Definitions for the embedding theorem of affine algebraic groups. The target
is identified with the existing determinant-localization general linear group
scheme. The embedding theorem itself is recorded separately in
`linear_algebraic_groups.affine_finite_type_faithful_representation`.

## Main declarations

* `GeneralLinearGroupSchemeModel k V`: interface for a scheme-theoretic
  `GL(V)`, as a `Scheme` carrying the relevant typeclass instances.
* `FaithfulLinearRepresentation G`: a faithful finite-dimensional
  representation of `G`, as a morphism of group schemes to a `GL(V)`
  model that is also a closed immersion.
* `HasFaithfulLinearRepresentation G`: existence of such a representation,
  stated as a `Prop`.
* `existsClosedImmersionToGeneralLinear k G`: the underlying scheme admits a
  closed immersion into a general linear group scheme.

## GitHub issue

Phase A3: <https://github.com/Langlandsproject/Langlands/issues/3>.
-/

open AlgebraicGeometry CategoryTheory Scheme

universe u v

namespace Langlands.AlgebraicGeometry

/-!
### Scheme-theoretic `GL(V)` interface

For a finite-dimensional vector space V, a choice of basis identifies GL(V)
with GL_n, where n is the dimension of V. The isomorphism below is an
isomorphism of group schemes with the existing determinant-localization
construction, not merely an identification of the underlying schemes.
-/

/-- A group scheme identified with the general linear group of a
finite-dimensional `k`-vector space `V`.

Blueprint: affine_group_schemes.faithful_linear_representation_definition
-/
structure GeneralLinearGroupSchemeModel (k : Type u) [Field k] (V : Type v)
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] where
  /-- The scheme modelling `GL(V)`. -/
  carrier : Scheme.{u}
  /-- The structure morphism to `Spec k`. -/
  over : carrier.Over (Spec (.of k))
  /-- The group object structure on `GL(V)`. -/
  grpObj : GrpObj (Scheme.asOver carrier (Spec (.of k)))
  /-- Identification with the determinant-localization general linear group
  of rank `dim V`, as an isomorphism of group schemes over the given field. -/
  generalLinearIso :
    letI := over
    letI := grpObj
    Grp.mk (Scheme.asOver carrier (Spec (.of k))) ≅
      TauCeti.GeneralLinear.groupScheme k (Module.finrank k V)

attribute [instance] GeneralLinearGroupSchemeModel.over
attribute [instance] GeneralLinearGroupSchemeModel.grpObj

/-!
### Faithful linear representations
-/

/-- A faithful finite-dimensional representation of an algebraic group `G`
over a field `k`: a finite-dimensional `k`-vector space `V`, a model
`generalLinear` of `GL(V)`, a morphism of schemes `rho : G ⟶ generalLinear.carrier`
that is compatible with the structure morphisms to `Spec k`, that is a
group homomorphism, and that is a closed immersion.

Blueprint: affine_group_schemes.faithful_linear_representation_definition
-/
structure FaithfulLinearRepresentation
    {k : Type u} [Field k] (G : Scheme.{u})
    [G.Over (Spec (.of k))]
    [IsAlgebraicGroup G (Spec (.of k))] where
  /-- The representation space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finiteDimensional : FiniteDimensional k V]
  /-- The scheme-theoretic `GL(V)` target. -/
  generalLinear : GeneralLinearGroupSchemeModel k V
  /-- The representation morphism. -/
  rho : G ⟶ generalLinear.carrier
  /-- The morphism is over `Spec k`. -/
  rhoIsOver : rho.IsOver (Spec (.of k))
  /-- The morphism is a homomorphism of group objects in `Over (Spec k)`.

  The `IsMonObj`/`MonObj` instances come from the `GrpObj` structures on
  `G` (via `IsAlgebraicGroup`) and on `generalLinear.carrier`. -/
  rhoIsMonHom : letI := rhoIsOver; IsMonHom (rho.asOver (Spec (.of k)))
  /-- Faithfulness: the underlying morphism of schemes is a closed immersion. -/
  isClosedImmersion_rho : IsClosedImmersion rho

attribute [instance] FaithfulLinearRepresentation.addCommGroup
attribute [instance] FaithfulLinearRepresentation.module
attribute [instance] FaithfulLinearRepresentation.finiteDimensional
attribute [instance] FaithfulLinearRepresentation.rhoIsOver
attribute [instance] FaithfulLinearRepresentation.rhoIsMonHom
attribute [instance] FaithfulLinearRepresentation.isClosedImmersion_rho

/-!
### Statement form of the embedding theorem

The following predicates record existence; defining a predicate does not
prove it. The affine embedding theorem is proved separately for the concrete
general linear group scheme.
-/

/-- Existence of a faithful finite-dimensional representation, as a `Prop`.

`k` is taken as an explicit argument: in the typeclass-on-scheme idiom,
`G : Scheme` does not pin down the base field, so callers must supply it. -/
def HasFaithfulLinearRepresentation (k : Type u) [Field k] (G : Scheme.{u})
    [G.Over (Spec (.of k))]
    [IsAlgebraicGroup G (Spec (.of k))] : Prop :=
  Nonempty (FaithfulLinearRepresentation (k := k) G)

/-- The underlying scheme of `G` admits a closed immersion into a general
linear group scheme. Group compatibility is supplied by a faithful
representation in the implication below. -/
def existsClosedImmersionToGeneralLinear (k : Type u) [Field k] (G : Scheme.{u})
    [G.Over (Spec (.of k))]
    [IsAlgebraicGroup G (Spec (.of k))] : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (generalLinear : GeneralLinearGroupSchemeModel k V)
    (rho : G ⟶ generalLinear.carrier),
      IsClosedImmersion rho

/-- The corollary form follows from a faithful representation by forgetting
the group-homomorphism structure. -/
theorem existsClosedImmersionToGeneralLinear_of_hasFaithfulLinearRepresentation
    (k : Type u) [Field k] (G : Scheme.{u})
    [G.Over (Spec (.of k))]
    [IsAlgebraicGroup G (Spec (.of k))] :
    HasFaithfulLinearRepresentation k G →
      existsClosedImmersionToGeneralLinear k G := by
  rintro ⟨R⟩
  exact ⟨R.V, R.addCommGroup, R.module, R.finiteDimensional,
    R.generalLinear, R.rho, R.isClosedImmersion_rho⟩

end Langlands.AlgebraicGeometry
