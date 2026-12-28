import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactOccurrenceBijection
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! # The classes at the specified infinitesimal character -/

noncomputable section

open CategoryTheory

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The genuine irreducible Harish-Chandra representations at a specified
infinitesimal character that contain a compact type from the given class
of genuine pseudospherical compact representations.

Blueprint: unitary_shimura.distinguished_factor
-/
def genuineHarishChandraRepresentationsContainingCompactType
    {G E A g : Type*} [Group G] [Group E] [Group A] [LieRing g] [LieAlgebra ℂ g]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
    (P : HarishChandraPair A g) (ι : C.preimage K →* A)
    (Q : ObjectProperty (FDRep ℂ (C.preimage K)))
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    (X : JointRepresentation A g) : Prop :=
  IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V ∧
  IsHarishChandraModule P X.compactAction X.lieAction ∧
  (preimageCover C K).IsGenuine (X.compactAction.comp ι) ∧
  HasInfinitesimalCharacter X.lieAction χ ∧
  ∃ a : Q.FullSubcategory, (X.restrictGroup ι).ContainsCompactType a.obj

end Langlands.RealCoveringGroups
