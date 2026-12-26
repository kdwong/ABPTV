import LanglandsLean.AlgebraicGeometry.DiagGroup
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # The split torus of a lattice

For a finite free abelian group M the group scheme D(M) has coordinate
algebra R[M]. A choice of basis identifies this algebra with a Laurent
polynomial algebra in rank(M) variables.
-/

open AlgebraicGeometry Langlands.AlgebraicGeometry

namespace Langlands.Tori

universe u

/-- A finite module over the integers is finitely generated as an additive monoid. -/
scoped instance (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    AddMonoid.FG M :=
  AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp ‹_›)

variable (R : CommRingCat.{u}) (M : Type u)
variable [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The underlying scheme of the split torus of the lattice M.

Blueprint: tori.split_torus
-/
noncomputable abbrev SplitTorus : Scheme.{u} := (diagGroupOver R M).left

end Langlands.Tori
