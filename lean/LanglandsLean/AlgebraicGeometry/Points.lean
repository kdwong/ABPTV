import LanglandsLean.AlgebraicGeometry.IsAlgebraicGroup
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The functor of points of a group scheme

For a `k`-algebra `R` the `R`-valued points are morphisms from `Spec R` to `G` over `Spec k`.
-/

open AlgebraicGeometry CategoryTheory Scheme

universe u

namespace Langlands.AlgebraicGeometry

/-- `Spec R` viewed as an `Over (Spec k)` object via the `k`-algebra
structure of `R`.

Blueprint: affine_group_schemes.points_functor_definition
-/
noncomputable def specOver (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The group of `R`-valued points of `G`.

Blueprint: affine_group_schemes.points_functor_definition
-/
abbrev points (k : Type u) [Field k]
    (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [GrpObj (Scheme.asOver G (Spec (CommRingCat.of k)))]
    (R : Type u) [CommRing R] [Algebra k R] :=
  specOver k R ⟶ Scheme.asOver G (Spec (CommRingCat.of k))

open scoped CategoryTheory.MonObj

/-- The `R`-points of `G` form a group, via Mathlib's `Hom.group`.

Blueprint: affine_group_schemes.points_form_group
-/
noncomputable instance points.instGroup (k : Type u) [Field k]
    (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [GrpObj (Scheme.asOver G (Spec (CommRingCat.of k)))]
    (R : Type u) [CommRing R] [Algebra k R] :
    Group (points k G R) :=
  inferInstance

/-- The over-morphism `specOver k R' ⟶ specOver k R` induced by a
`k`-algebra homomorphism `f : R →ₐ[k] R'`. (Note the reversal: `Spec`
is contravariant on rings.)

Blueprint: affine_group_schemes.points_functor_definition
-/
noncomputable def specOverHom (k : Type u) [Field k]
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') : specOver k R' ⟶ specOver k R := by
  refine Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) ?_
  show Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap k R'))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => f.commutes x

/-- Functoriality in `R`: a `k`-algebra homomorphism `R →ₐ[k] R'` induces
a function `points k G R → points k G R'` by precomposing with
`specOverHom k f`.

Blueprint: affine_group_schemes.points_functor_definition
-/
noncomputable def points.map (k : Type u) [Field k]
    (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [GrpObj (Scheme.asOver G (Spec (CommRingCat.of k)))]
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') : points k G R → points k G R' :=
  fun p => specOverHom k f ≫ p

/-- `points.map` of an algebra homomorphism preserves the group structure.

Statement form; the formal proof packages `Hom(-, G)` as a functor of
monoid objects valued in Cartesian-monoidal categories, and follows from
`Hom.group` (`Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_`) being
natural in the first argument. The missing Mathlib machinery is
`Hom.group`'s naturality lemma in the source variable.

Blueprint: affine_group_schemes.points_form_group
-/
theorem points.map_is_group_hom (k : Type u) [Field k]
    (G : Scheme.{u}) [G.Over (Spec (CommRingCat.of k))]
    [GrpObj (Scheme.asOver G (Spec (CommRingCat.of k)))]
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (p q : points k G R) :
    points.map k G f (p * q) = points.map k G f p * points.map k G f q := by
  -- p * q = lift p q ≫ μ (definition of Hom.group's mul).
  -- points.map f p = specOverHom k f ≫ p.
  -- Want: specOverHom k f ≫ (lift p q ≫ μ) =
  --       lift (specOverHom k f ≫ p) (specOverHom k f ≫ q) ≫ μ.
  -- This is comp_lift + associativity.
  show specOverHom k f ≫ (CartesianMonoidalCategory.lift p q ≫ MonObj.mul) =
    CartesianMonoidalCategory.lift (specOverHom k f ≫ p)
      (specOverHom k f ≫ q) ≫ MonObj.mul
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]

end Langlands.AlgebraicGeometry
