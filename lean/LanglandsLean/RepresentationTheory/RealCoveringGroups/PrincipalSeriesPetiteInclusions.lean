import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteUnitarityTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesUnitarityDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenConstituentUnitarity

/-!
# Corollary 13.22 on the original distinguished principal-series constituents

Home entry: `unitary_shimura.real_classical_injection`.
Both inclusions are proved using the existing detection predicates and the
existing complementary series of the original normalized principal series.
The target inducing character and distinguished compact type are trivial.

The named hypotheses `h13_10` and `h13_21` are the corresponding Hermitian
existence comparison and Proposition 13.21 on the specified domain. They
are theorem hypotheses, not axioms. Equality of the petite Weyl constituent
sets is used when supplying `h13_21`. No verification of these prerequisite
proofs, or extension of Proposition 13.21 to complex parameters, is claimed.

## Conversion glossary

`Multiplicative A` is the standard multiplicative notation for the additive
Cartan algebra in the original logarithm. Real scalars on each ordinary
complex quotient are restricted from its complex scalar action. The
parameter comparison is precomposition with the given real Cartan isomorphism.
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

local instance inclusionLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance inclusionLieGroup' : LieGroup IG' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)


local instance inclusionPrincipalAdd (ν : A →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) _
local instance inclusionPrincipalAdd' (η : A' →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' (η)).toSubmodule := Submodule.addCommGroup (R := ℂ) _

variable
  (hJ : ∀ ν : A →ₗ[ℝ] ℂ,
    HasDistinguishedJointTypeSubquotient μ (normalizedPrincipalSeries IG B K m logA δ roots
      (ν)).toRepresentation (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))
  (hJ' : ∀ η : A' →ₗ[ℝ] ℂ,
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) (normalizedPrincipalSeries
      IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots' (η)).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      (η)))



variable (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
  (S : Set (A →ₗ[ℝ] ℂ)) (S' : Set (A' →ₗ[ℝ] ℂ)) (hS : (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ''
    S = S')
  (h13_10 : ∀ ν ∈ S,
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    (∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b) ↔
      ∃ b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ,
        IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
          X'.lieAction) b')
  (h13_21 : ∀ ν ∈ S,
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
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
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' →
      (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ S) ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ S') ∧
    (DetectsUnitarity IG B K m logA δ roots μ C →
      (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ S' ⊆ (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
        D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦ (normalizedPrincipalSeries
        IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦ (normalizedPrincipalSeriesLieAction IG
        B K m logA δ roots (ν)))) ∩ S)) := by
  constructor
  · intro hdetect η hη
    obtain ⟨ν, ⟨hν, hνS⟩, rfl⟩ := hη
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    have hu : IsUnitarizable X.compactAction (realLieAction X.lieAction) :=
      (isUnitarizableDistinguishedConstituent_iff_chosen μ (normalizedPrincipalSeries IG B K m logA
        δ roots (ν)).toRepresentation (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))
        (hJ ν)).mp hν
    have hu' : IsUnitarizable X'.compactAction (realLieAction X'.lieAction) :=
      unitarizable_of_petite_positivity_transfer μ (Representation.trivial ℂ K' ℂ) X.compactAction
        (realLieAction X.lieAction) X'.compactAction (realLieAction X'.lieAction) C C'
        (h13_10 ν hνS).mp (h13_21 ν hνS) (hdetect ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)
          (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) hu
    refine ⟨?_, ?_⟩
    · exact (isUnitarizableDistinguishedConstituent_iff_chosen (Representation.trivial ℂ K' ℂ)
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots' ((fun ν
          : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation
          (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
          roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
          D.toLinearMap) ν))).mpr hu'
    · rw [← hS]
      exact ⟨ν, hνS, rfl⟩
  · intro hdetect η hη
    obtain ⟨ν, hνS, rfl⟩ := hS.symm ▸ hη.2
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    have hu' : IsUnitarizable X'.compactAction (realLieAction X'.lieAction) :=
      (isUnitarizableDistinguishedConstituent_iff_chosen (Representation.trivial ℂ K' ℂ)
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots' ((fun ν
          : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation
          (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
          roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
          D.toLinearMap) ν))).mp hη.1
    have hu : IsUnitarizable X.compactAction (realLieAction X.lieAction) :=
      unitarizable_of_petite_positivity_transfer (Representation.trivial ℂ K' ℂ) μ X'.compactAction
        (realLieAction X'.lieAction) X.compactAction (realLieAction X.lieAction) C' C
        (h13_10 ν hνS).mpr
        (fun b' b hb' hb ↦ (h13_21 ν hνS b b' hb hb').symm)
        (hdetect ν (hJ ν)) hu'
    refine ⟨ν, ⟨?_, hνS⟩, rfl⟩
    exact (isUnitarizableDistinguishedConstituent_iff_chosen μ
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)) (hJ ν)).mpr hu

include hJ hJ' hS h13_10 h13_21 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Detection on both sides gives equality and an injective parameter comparison.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem corollary1322_eq_of_both_detect
    (hdetect : DetectsUnitarity IG B K m logA δ roots μ C)
    (hdetect' : DetectsSphericalUnitarity IG' B' K' logA' roots' m' C') :
    (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ S) =
      (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
      (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
      (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ S' ∧ Function.Injective (fun ν : A →ₗ[ℝ] ℂ ↦
      ν.comp D.toLinearMap) := by
  have h := corollary1322 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' S S' hS h13_10 h13_21
  exact ⟨Set.Subset.antisymm (h.1 hdetect') (h.2 hdetect), parameterComparison_injective D⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Both inclusions of Corollary 13.22 on the entire real parameter domain.
Each conclusion uses only its own detection hypothesis. Reducibility
parameters are included.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem corollary1322_real
    (hreal13_10 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    (∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b) ↔
      ∃ b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ,
        IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
          X'.lieAction) b')
    (hreal13_21 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
    let X := (distinguishedJointRepresentation (K := K) (g := ℂ ⊗[ℝ] GroupLieAlgebra IG G) (U := U)
      (V := (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule) (μ := μ) (ρ :=
      (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν))) (hJ (ν)))
    let X' := (distinguishedJointRepresentation (K := K') (g := ℂ ⊗[ℝ] GroupLieAlgebra IG' G') (U :=
      ℂ) (V := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toSubmodule) (μ := (Representation.trivial ℂ
      K' ℂ)) (ρ := (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
      roots' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν)).toRepresentation) (d :=
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
      ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) ν))) (hJ' ((fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp
      D.toLinearMap) ν)))
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let : Module ℝ X'.V := Module.restrictScalars ℝ ℂ X'.V
    let : IsScalarTower ℝ ℂ X'.V := IsScalarTower.restrictScalars ℝ ℂ X'.V
    ∀ (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (b' : X'.V →ₗ⋆[ℂ] X'.V →ₗ[ℂ] ℂ),
      IsNormalizedHermitianForm μ X.compactAction (realLieAction X.lieAction) b →
      IsNormalizedHermitianForm (Representation.trivial ℂ K' ℂ) X'.compactAction (realLieAction
        X'.lieAction) b' →
      (IsNonnegativeOnCompactFamily C X.compactAction b ↔
        IsNonnegativeOnCompactFamily C' X'.compactAction b'))
    :
    (DetectsSphericalUnitarity IG' B' K' logA' roots' m' C' →
      (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im = 0})
        ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
          (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
          (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
          (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0}) ∧
    (DetectsUnitarity IG B K m logA δ roots μ C →
      (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
        (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
        (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0} ⊆
        (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
          (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
          (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im =
          0})) := by
  exact corollary1322 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' _ _ (parameterComparison_image_real D) hreal13_10 hreal13_21

end OriginalFamilies

end Langlands.RealCoveringGroups
