import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteUnitarityTransfer
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.PrincipalSeriesUnitarityDetection
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ChosenConstituentUnitarity

/-!
# Complementary series of the distinguished constituents

Corollary 13.22 compares the two series on a specified parameter domain
under the Hermitian comparison of Theorem 13.10 and the positivity
comparison of Proposition 13.21. Theorem 13.24 applies the spherical
detection criterion of Theorem 13.23 on the entire real domain.
-/

noncomputable section

open Representation
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency true

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local irreducible] distinguishedJointRepresentation

section OriginalFamilies

variable {E H G A M U E' H' G' A' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (IG : ModelWithCorners ℝ E H) [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup IG ∞ G]
  [AddCommGroup A] [Module ℝ A] [Group M]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
  (δ : Representation ℂ M U) (roots : Finset (A →ₗ[ℝ] ℝ))
  (μ : Representation ℂ K U)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (IG' : ModelWithCorners ℝ E' H') [Group G'] [TopologicalSpace G']
  [ChartedSpace H' G'] [LieGroup IG' ∞ G']
  [AddCommGroup A'] [Module ℝ A'] [Group M']
  (B' K' : Subgroup G') (m' : B' →* M') (logA' : B' →* Multiplicative A')
  (roots' : Finset (A' →ₗ[ℝ] ℝ)) (D : A' ≃ₗ[ℝ] A)

attribute [local instance] normalizedPrincipalSeriesAddCommGroup
attribute [local instance 50] complexModuleReal complexModuleScalarTower

set_option quotPrecheck false
local notation "P(" ν ")" => normalizedPrincipalSeries IG B K m logA δ roots ν
local notation "d(" ν ")" => normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν
local notation "P'(" η ")" => normalizedPrincipalSeries IG' B' K' m' logA'
  (Representation.trivial ℂ M' ℂ) roots' η
local notation "d'(" η ")" => normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
  (Representation.trivial ℂ M' ℂ) roots' η
local notation "μ₀" => Representation.trivial ℂ K' ℂ
local notation "CS" => distinguishedComplementarySeries μ
  (fun ν ↦ (P(ν)).toRepresentation) (fun ν ↦ d(ν))
local notation "CS'" => distinguishedComplementarySeries μ₀
  (fun η ↦ (P'(η)).toRepresentation) (fun η ↦ d'(η))
local notation "pull" => (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)

variable
  (hJ : ∀ ν : A →ₗ[ℝ] ℂ,
    HasDistinguishedJointTypeSubquotient μ (normalizedPrincipalSeries IG B K m logA δ roots
      ν).toRepresentation (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν))
  (hJ' : ∀ η : A' →ₗ[ℝ] ℂ,
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) (normalizedPrincipalSeries
      IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots' η).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots' η))

variable (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
  (S : Set (A →ₗ[ℝ] ℂ)) (S' : Set (A' →ₗ[ℝ] ℂ))
  (hS : (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' S = S')
  (h13_10 : ∀ ν ∈ S,
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (ν.comp D.toLinearMap))
    (∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b) ↔
      ∃ b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ,
        IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
          X'.lieAction) b')
  (h13_21 : ∀ ν ∈ S,
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (ν.comp D.toLinearMap))
    ∀ (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ),
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b →
      IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
        X'.lieAction) b' →
      (IsNonnegativeOnCompactFamily C X.compactAction b ↔
        IsNonnegativeOnCompactFamily C' X'.compactAction b'))

include hJ hJ' hS h13_10 h13_21 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Both conclusions of Corollary 13.22 on the specified parameter domain.
The existing detection predicates are applied to the original distinguished
ordinary quotients. The statements of Theorem 13.10 and Proposition 13.21
are explicit hypotheses; their proofs are not verified by this corollary.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem corollary1322 :
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' → pull '' (CS ∩ S) ⊆ CS' ∩ S') ∧
    (DetectsUnitarity IG B K m logA δ roots μ C → CS' ∩ S' ⊆ pull '' (CS ∩ S)) := by
  constructor
  · intro hdetect η hη
    obtain ⟨ν, ⟨hν, hνS⟩, rfl⟩ := hη
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (pull ν))
    have hu : IsUnitarizable X.compactAction (realLieAction X.lieAction) :=
      (isUnitarizableDistinguishedConstituent_iff_chosen μ _ _ (hJ ν)).mp hν
    have hu' : IsUnitarizable X'.compactAction (realLieAction X'.lieAction) :=
      unitarizable_of_petite_positivity_transfer μ μ₀ X.compactAction
        (realLieAction X.lieAction) X'.compactAction (realLieAction X'.lieAction) C C'
        (h13_10 ν hνS).mp (h13_21 ν hνS) (hdetect (pull ν)
          (hJ' (pull ν))) hu
    refine ⟨?_, ?_⟩
    · exact (isUnitarizableDistinguishedConstituent_iff_chosen μ₀ _ _ (hJ' (pull ν))).mpr hu'
    · rw [← hS]
      exact ⟨ν, hνS, rfl⟩
  · intro hdetect η hη
    obtain ⟨ν, hνS, rfl⟩ := hS.symm ▸ hη.2
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (pull ν))
    have hu' : IsUnitarizable X'.compactAction (realLieAction X'.lieAction) :=
      (isUnitarizableDistinguishedConstituent_iff_chosen μ₀ _ _ (hJ' (pull ν))).mp hη.1
    have hu : IsUnitarizable X.compactAction (realLieAction X.lieAction) :=
      unitarizable_of_petite_positivity_transfer μ₀ μ X'.compactAction
        (realLieAction X'.lieAction) X.compactAction (realLieAction X.lieAction) C' C
        (h13_10 ν hνS).mpr
        (fun b' b hb' hb ↦ (h13_21 ν hνS b b' hb hb').symm)
        (hdetect ν (hJ ν)) hu'
    refine ⟨ν, ⟨?_, hνS⟩, rfl⟩
    exact (isUnitarizableDistinguishedConstituent_iff_chosen μ _ _ (hJ ν)).mpr hu

include hJ hJ' hS h13_10 h13_21 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Detection on both sides gives equality and an injective parameter comparison.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem corollary1322_eq_of_both_detect
    (hdetect : DetectsUnitarity IG B K m logA δ roots μ C)
    (hdetect' : DetectsSphericalUnitarity IG' B' K' logA' roots' m' C') :
    pull '' (CS ∩ S) = CS' ∩ S' ∧ Function.Injective pull := by
  have h := corollary1322 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' S S' hS h13_10 h13_21
  exact ⟨Set.Subset.antisymm (h.1 hdetect') (h.2 hdetect), parameterComparison_injective D⟩

local notation "realCS" => CS ∩ {ν | ∀ x, (ν x).im = 0}
local notation "realCS'" => CS' ∩ {η | ∀ x, (η x).im = 0}

variable
    (hreal13_10 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (ν.comp D.toLinearMap))
    (∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b) ↔
      ∃ b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ,
        IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
          X'.lieAction) b')
    (hreal13_21 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := distinguishedJointRepresentation (hJ ν)
    let X' := distinguishedJointRepresentation (hJ' (ν.comp D.toLinearMap))
    ∀ (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ),
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b →
      IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
        X'.lieAction) b' →
      (IsNonnegativeOnCompactFamily C X.compactAction b ↔
        IsNonnegativeOnCompactFamily C' X'.compactAction b'))
    (h13_23 : DetectsSphericalUnitarity IG' B' K' logA' roots' m' C')

include hJ hJ' hreal13_10 hreal13_21 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Both inclusions of Corollary 13.22 on the entire real parameter domain.
Each conclusion uses only its own detection hypothesis. Reducibility
parameters are included.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem corollary1322_real :
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' → pull '' realCS ⊆ realCS') ∧
    (DetectsUnitarity IG B K m logA δ roots μ C → realCS' ⊆ pull '' realCS) := by
  exact corollary1322 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' _ _ (parameterComparison_image_real D) hreal13_10 hreal13_21

include hJ hJ' hreal13_10 hreal13_21 h13_23 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Theorem 13.24, with Theorem 13.23 admitted as a named hypothesis.
The prerequisite statements are exactly those of Corollary 13.22.
The conclusion includes every real parameter, including reducibility points.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324 : pull '' realCS ⊆ realCS' := by
  exact (corollary1322_real IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' hreal13_10 hreal13_21).1 h13_23

include hJ hJ' hreal13_10 hreal13_21 h13_23 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Pointwise unitarity transfer in Theorem 13.24 for each real parameter.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324_unitarizable (ν : A →ₗ[ℝ] ℂ) (hνreal : ∀ x, (ν x).im = 0)
    (hν : IsUnitarizableDistinguishedConstituent (P(ν)).toRepresentation d(ν) μ) :
    IsUnitarizableDistinguishedConstituent (P'(pull ν)).toRepresentation d'(pull ν) μ₀ := by
  have h := theorem1324 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' hreal13_10 hreal13_21 h13_23
  exact (h ⟨ν, ⟨hν, hνreal⟩, rfl⟩).1

/-- The specified parameter comparison is injective on the real complementary
series, as a restriction of an injective map on the entire complex dual.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324_injOn : Set.InjOn pull realCS :=
  (parameterComparison_injective D).injOn

end OriginalFamilies

end Langlands.RealCoveringGroups
