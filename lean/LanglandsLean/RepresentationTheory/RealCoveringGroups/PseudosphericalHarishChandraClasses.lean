import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactOccurrenceBijection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! # The classes at the specified infinitesimal character -/

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance pseudosphericalHarishChandraClassesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The genuine irreducible Harish-Chandra representations at a specified
infinitesimal character that contain a compact type from the given class
of genuine pseudospherical compact representations.

Blueprint: unitary_shimura.distinguished_factor
-/
def genuineHarishChandraRepresentationsContainingCompactType
    {G E EG : Type*} [Group G] [Group E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG E] [LieGroup 𝓘(ℝ, EG) ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
    (EK : Type*) [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)]
    [CompactSpace (C.preimage K)]
    (Q : ObjectProperty (FDRep ℂ (C.preimage K)))
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E)) →ₐ[ℂ] ℂ)
    (X : JointRepresentation (C.preimage K) (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) E)) : Prop :=
  let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
  let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
  IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V ∧
  IsHarishChandraModule (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (C.preimage K).subtype
    X.compactAction X.lieAction ∧
  (preimageCover C K).IsGenuine X.compactAction ∧ HasInfinitesimalCharacter X.lieAction χ ∧
  ∃ a : Q.FullSubcategory, X.ContainsCompactType a.obj

end Langlands.RealCoveringGroups
