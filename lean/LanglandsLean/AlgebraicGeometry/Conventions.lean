import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.Monoidal.Grp_

/-!
# Group schemes over a base

A group scheme over a scheme `S` is a group object `Scheme.asOver G S`
in the category of schemes over `S`. Affineness, local finite type and smoothness
refer to the structure morphism `G ↘ S`. The first two conditions define an
affine algebraic group here. Smoothness is imposed separately when required.
-/
