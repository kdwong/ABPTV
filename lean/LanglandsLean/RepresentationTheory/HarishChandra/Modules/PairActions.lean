import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Category

/-! # The two actions on an object of the category of pair modules -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK P)

private theorem relations (v : X.obj) : Relations P X.obj.ρ v :=
  (exists_joint_iff P X.obj.ρ).mp X.property v

/-- The action of the compact group on the underlying vector space.

Blueprint: harish_chandra.pair_actions
-/
def compact : Representation ℂ K X.obj :=
  ⟨⟨fun k ↦ X.obj.ρ (FreeMonoid.of (.inl k)), LinearMap.ext fun v ↦ (relations X v).one⟩,
    fun k l ↦ LinearMap.ext fun v ↦ (relations X v).mul k l⟩

/-- The action of the complex Lie algebra on the same vector space.

Blueprint: harish_chandra.pair_actions
-/
def differential : g →ₗ⁅ℂ⁆ Module.End ℂ X.obj :=
  ⟨⟨⟨fun Z ↦ X.obj.ρ (FreeMonoid.of (.inr Z)),
     fun Y Z ↦ LinearMap.ext fun v ↦ (relations X v).add Y Z⟩,
    fun c Z ↦ LinearMap.ext fun v ↦ (relations X v).smul c Z⟩,
    fun {Y Z} ↦ LinearMap.ext fun v ↦ (relations X v).lie Y Z⟩

/-- The simultaneous action is the action of the original object.

Blueprint: harish_chandra.pair_actions
-/
theorem joint_eq : joint X.compact X.differential = X.obj.ρ :=
  FreeMonoid.hom_eq (by rintro (_|_) <;> rfl)

/-- The recovered actions are compatible for the given pair.

Blueprint: harish_chandra.pair_actions
-/
theorem compatible : IsGKModule P X.compact X.differential := by
  apply isGKModule_of_relations
  rw [joint_eq]
  exact relations X

end Langlands.HarishChandra.GK
