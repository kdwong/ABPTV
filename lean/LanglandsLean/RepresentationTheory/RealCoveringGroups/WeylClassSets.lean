import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylRepresentations

noncomputable section

namespace Langlands.RealCoveringGroups

variable {G : Type*} [Group G] (A K : Subgroup G)
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
set_option quotPrecheck false in
local notation "W" => ↥N ⧸ A.subgroupOf N

set_option maxHeartbeats 220000

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The irreducible petite Weyl classes of Definition 9.1. -/
def petiteIrreducibleWeylTypes
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (w : W ≃* P.weylGroup) : Set (WeylType A K) :=
  Set.range fun x : {σ : (σ : FDRep ℂ W) ×' Representation.IsIrreducible σ.ρ //
      IsPetiteWeylRepresentation P b (MonoidHom.comp σ.1.ρ w.symm.toMonoidHom)} ↦
    weylTypeMk A K x.val.1 x.val.2


end Langlands.RealCoveringGroups
