import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDegree

/-! # Products of Lie modules -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g J : Type*} [LieRing g] [LieAlgebra ℂ g]
  {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (σ : ∀ j, g →ₗ⁅ℂ⁆ End ℂ (V j))

/-- The action on the unrestricted direct product of Lie modules.

Blueprint: harish_chandra.product_action
-/
def productAction : g →ₗ⁅ℂ⁆ End ℂ (∀ j, V j) where
  toFun X := LinearMap.pi fun j ↦ (σ j X).comp (LinearMap.proj j)
  map_add' X Y := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    exact LinearMap.congr_fun (map_add (σ j) X Y) (v j)
  map_smul' c X := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    exact LinearMap.congr_fun (map_smul (σ j) c X) (v j)
  map_lie' {X Y} := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    exact LinearMap.congr_fun ((σ j).map_lie X Y) (v j)

/-- Each coordinate projection intertwines the actions.

Blueprint: harish_chandra.product_action
-/
theorem productAction_apply (X : g) (v : ∀ j, V j) (j : J) :
    productAction σ X v j = σ j X (v j) := rfl

end Langlands.HarishChandra.Osborne
