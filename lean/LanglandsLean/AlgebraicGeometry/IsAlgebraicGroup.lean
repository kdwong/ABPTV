import LanglandsLean.AlgebraicGeometry.Conventions

/-!
# Affine group schemes and algebraic groups

An algebraic group is an affine group scheme locally of finite type over its base.
-/

open AlgebraicGeometry CategoryTheory Scheme

namespace Langlands.AlgebraicGeometry

/-- An affine group scheme over `S` is a group object over `S` with affine structure morphism.

Blueprint: affine_group_schemes.affine_group_scheme_definition
-/
class IsAffineGroupScheme (G S : Scheme) [G.Over S]
    extends GrpObj (Scheme.asOver G S), IsAffineHom (G ↘ S)

/-- An affine algebraic group over `S` is an affine group scheme locally of finite type.

Blueprint: affine_group_schemes.algebraic_group_definition
-/
class IsAlgebraicGroup (G S : Scheme) [G.Over S]
    extends IsAffineGroupScheme G S, LocallyOfFiniteType (G ↘ S)

/-- An affine structure morphism makes a group scheme affine.

Blueprint: affine_group_schemes.affine_group_scheme_definition
-/
instance instIsAffineGroupScheme (G S : Scheme) [G.Over S]
    [GrpObj (Scheme.asOver G S)] [IsAffineHom (G ↘ S)] :
    IsAffineGroupScheme G S where

/-- An affine group scheme locally of finite type is an algebraic group.

Blueprint: affine_group_schemes.algebraic_group_definition
-/
instance instIsAlgebraicGroup (G S : Scheme) [G.Over S]
    [IsAffineGroupScheme G S] [LocallyOfFiniteType (G ↘ S)] :
    IsAlgebraicGroup G S where

end Langlands.AlgebraicGeometry
