import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.IsSimple

/-! # A complex Cartan compatible with ordinary split exponents -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s g u I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  (j : s →ₗ⁅ℂ⁆ g) (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra]
  (H : t) (i : u →ₗ⁅ℂ⁆ g) (B : I → t)

/-- The nilradical lies in the positive subalgebra, and the split directions
commute with the remaining positive operators modulo the nilradical.

Blueprint: harish_chandra.cartan_refinement
-/
structure IsCartanRefinement : Prop where
  regular : ∀ α : t.root, (α.1 H).re ≠ 0
  positive : ∀ Y, ∃ X : positiveRootSubalgebra t H, j X = i Y
  stable : ∀ X : t, ∀ Y, ∃ Z, ⁅j X,i Y⁆ = i Z
  normalizes : ∀ X : positiveRootSubalgebra t H, ∀ Y, ∃ Z, ⁅j X,i Y⁆ = i Z
  split : ∀ y, ∀ X : positiveRootSubalgebra t H, ∃ Z, ⁅j (B y),j X⁆ = i Z

end Langlands.HarishChandra.Jacquet
