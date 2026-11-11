import LanglandsLean.AlgebraicGeometry.GeneralLinearHopf
import LanglandsLean.AlgebraicGeometry.IsAlgebraicGroup
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding

/-!
# Embedding the original algebraic group into the original general linear group

The home node is `linear_algebraic_groups.embedding_theorem`, in
`AlgebraicGroups.LinearAlgebraicGroups`. This is the standard embedding
theorem used as background for the integration paragraph following
ABPTV (4.3), p. 710; it is not a separately numbered ABPTV theorem.

## Conversion glossary

The source is the original Scheme G with the existing IsAlgebraicGroup
instances. It is regarded as `Grp.mk (Scheme.asOver G (Spec k))`, and its
affineness follows from the existing affine structural morphism. This
same group object belongs to the existing affine-group-scheme category
used by the checked embedding theorem. The target is the original
`Examples.GLn.over`, whose Hopf group structure and definitional
agreement with the reused general linear object are already proved.
No source or target scheme, coordinate ring, or point carrier is replaced.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
universe u
namespace Langlands.AlgebraicGeometry

/-- Every original algebraic-group scheme over any field has an actual group-scheme closed immersion into an original general linear group, without any supplied embedding or representation.

Blueprint: linear_algebraic_groups.embedding_theorem
-/
theorem exists_closedImmersion_generalLinear
    {k : Type u} [Field k] (G : Scheme.{u})
    [G.Over (Spec (.of k))] [IsAlgebraicGroup G (Spec (.of k))] :
    ∃ (n : ℕ) (f : Grp.mk (Scheme.asOver G (Spec (.of k))) ⟶
      @Grp.mk (Over (Spec (.of k))) inferInstance inferInstance
        (Examples.GLn.over (.of k) n) (Examples.GLn.grpObj (.of k) n)),
      IsClosedImmersion f.hom.hom.left := by
  let G' : TauCeti.AffineGroupSchemeCat (.of k) :=
    ⟨Grp.mk (Scheme.asOver G (Spec (.of k))), by
      change IsAffine G
      exact isAffine_of_isAffineHom (G ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType G'.obj.X.hom := by
    change LocallyOfFiniteType (G ↘ Spec (.of k))
    infer_instance
  exact TauCeti.AffineGroupSchemeCat.exists_isClosedImmersion_generalLinear G'

end Langlands.AlgebraicGeometry
