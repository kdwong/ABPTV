import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # The degree filtration modulo a Lie subalgebra -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g)

/-- Standard filtration from a generating subspace.

Blueprint: harish_chandra.osborne_filtration
-/
def filtration : ℕ → Submodule ℂ V
  | 0 => W
  | n+1 => filtration n ⊔ ⨆ X : g, (filtration n).map (σ X)

/-- The preceding degree together with the symbols of the subalgebra.

Blueprint: harish_chandra.osborne_filtration
-/
def lower : ℕ → Submodule ℂ V
  | 0 => ⊥
  | n+1 => filtration σ W n ⊔ ⨆ Y : u, (filtration σ W n).map (σ (i Y))

end Langlands.HarishChandra.Osborne
