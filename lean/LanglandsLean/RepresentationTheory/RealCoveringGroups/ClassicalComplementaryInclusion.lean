import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesPetiteInclusions

/-!
# Theorem 13.24 at real infinitesimal character

Home entry: `unitary_shimura.classical_real_inclusion`.
The paragraph before Proposition 13.21 in ABPTV restricts consideration to
real infinitesimal characters. Theorem 13.24 retains that restriction.
Its full conclusion follows from the forward implication of Corollary 13.22.

Theorem 13.23 is admitted as the explicit hypothesis `h13_23`, using the
existing `DetectsSphericalUnitarity` predicate. No proof of that theorem is
asserted. The hypotheses `hreal13_10` and `hreal13_21` are precisely the
prerequisite statements retained in the verified Corollary 13.22. In the
classical application Lemma 10.9 and Proposition 12.11 give the constituent
equality required to supply Proposition 13.21. They are not unitarity
classification assumptions. No covering detection hypothesis is required.

## Conversion glossary

`Multiplicative A` writes the additive split Cartan multiplicatively in the
original Borel logarithm. The real scalar action on each distinguished
complex quotient is its restriction of scalars. A real parameter is a
complex-valued real-linear functional whose values have zero imaginary part.
The map on parameters is precomposition with the specified Cartan isomorphism.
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

local instance classicalInclusionLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance classicalInclusionLieGroup' : LieGroup IG' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)


local instance classicalInclusionPrincipalAdd (ν : A →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) _
local instance classicalInclusionPrincipalAdd' (η : A' →ₗ[ℝ] ℂ) :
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


variable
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
    (h13_23 : DetectsSphericalUnitarity IG' B' K' logA' roots' m' C')

include hJ hJ' hreal13_10 hreal13_21 h13_23 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Theorem 13.24, with Theorem 13.23 admitted as a named hypothesis.
The prerequisite statements are exactly those of Corollary 13.22.
The conclusion includes every real parameter, including reducibility points.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324 :
    (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' ((distinguishedComplementarySeries μ (fun ν ↦
        (normalizedPrincipalSeries IG B K m logA δ roots (ν)).toRepresentation) (fun ν ↦
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots (ν)))) ∩ {ν | ∀ x, (ν x).im = 0})
        ⊆
        (distinguishedComplementarySeries (Representation.trivial ℂ K' ℂ) (fun η ↦
          (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ) roots'
          (η)).toRepresentation) (fun η ↦ (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
          (Representation.trivial ℂ M' ℂ) roots' (η)))) ∩ {η | ∀ x, (η x).im = 0} := by
  exact (corollary1322_real IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' hreal13_10 hreal13_21).1 h13_23

include hJ hJ' hreal13_10 hreal13_21 h13_23 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Pointwise unitarity transfer in Theorem 13.24 for each real parameter.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324_unitarizable (ν : A →ₗ[ℝ] ℂ) (hνreal : ∀ x, (ν x).im = 0)
    (hν : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) μ) :
    IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG' B' K' m' logA' (Representation.trivial ℂ M' ℂ)
        roots' (ν.comp D.toLinearMap)).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA'
        (Representation.trivial ℂ M' ℂ) roots' (ν.comp D.toLinearMap))
      (Representation.trivial ℂ K' ℂ) := by
  have h := theorem1324 IG B K m logA δ roots μ IG' B' K' m' logA' roots'
    D hJ hJ' C C' hreal13_10 hreal13_21 h13_23
  exact (h ⟨ν, ⟨hν, hνreal⟩, rfl⟩).1

/-- The specified parameter comparison is injective on the real complementary
series, as a restriction of an injective map on the entire complex dual.

Blueprint: unitary_shimura.classical_real_inclusion
-/
theorem theorem1324_injOn :
    Set.InjOn (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)
      (distinguishedComplementarySeries μ
        (fun ν ↦ (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation)
        (fun ν ↦ normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) ∩
        {ν | ∀ x, (ν x).im = 0}) :=
  (parameterComparison_injective D).injOn

end OriginalFamilies

end Langlands.RealCoveringGroups
