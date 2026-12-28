import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Ordinary simultaneous weights of a nilpotent quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V g u I : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]

/-- An ordinary weight for the transposes, before any half-trace correction.

Blueprint: harish_chandra.ordinary_weight
-/
def IsOrdinaryWeight (σ : g →ₗ⁅ℂ⁆ End ℂ V) (i : u →ₗ⁅ℂ⁆ g)
    (Z : I → g) (μ : I → ℂ) : Prop :=
  ∃ f : Dual ℂ V, f ≠ 0 ∧ (∀ X v, f (σ (i X) v) = 0) ∧
    ∀ y v, f (σ (Z y) v) = μ y • f v

end Langlands.HarishChandra.Jacquet
