import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylBaseIndependence

noncomputable section

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

/-- Changing the simple base leaves the set of irreducible petite
Weyl classes unchanged. -/
theorem petiteIrreducibleWeylTypes_base_eq
    {G : Type*} [Group G] (A K : Subgroup G)
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b b' : P.Base)
    (w : (↥(K ⊓ Subgroup.normalizer (A : Set G)) ⧸
      Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set G))) ≃* P.weylGroup) :
    petiteIrreducibleWeylTypes A K P b w = petiteIrreducibleWeylTypes A K P b' w := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨r, h⟩, rfl⟩
    exact ⟨⟨r, (isPetiteWeylRepresentation_base_iff P b b' _).mp h⟩, rfl⟩
  · rintro _ ⟨⟨r, h⟩, rfl⟩
    exact ⟨⟨r, (isPetiteWeylRepresentation_base_iff P b b' _).mpr h⟩, rfl⟩

end Langlands.RealCoveringGroups
