import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # Independence of the orientations of the compact generators -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false in
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Individual sign choices for the compact generators preserve both
spherical assertions for the same Weyl identification.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem sphericalPetiteClassification_iff_of_signed_generators
    {G E H ι Rts U V : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [Fintype Rts] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V]
    (P : RootPairing Rts ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [CompactSpace K]
    (Z Z' : ι → GroupLieAlgebra I K) (hZ : ∀ i, Z' i = Z i ∨ Z' i = -Z i)
    (w : W[A, K] ≃* P.weylGroup) :
    SphericalPetiteClassification P b A K Z w ↔ SphericalPetiteClassification P b A K Z' w := by
  have hpet : petiteCompactTypes A K Z (Representation.trivial ℂ ↥(A ⊓ K) ℂ) =
      petiteCompactTypes A K Z' (Representation.trivial ℂ ↥(A ⊓ K) ℂ) := by
    ext τ
    simp only [petiteCompactTypes, Set.mem_ofPred_eq]
    rw [hasCompactTypeLevelAtMost_iff_of_sign Z Z' 2 hZ τ]
  simp only [SphericalPetiteClassification, petiteWeylConstituents, hpet]

end Langlands.RealCoveringGroups
