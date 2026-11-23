import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalComplementaryInclusion

/-! # The classical injection at complex parameters

The factor data are those of the connected classical simple factors in the
Section 8 reduction. The admitted forward reduction takes the real
covering-to-spherical implications on these factors and gives the ambient
implication for the prescribed linear pseudospherical character.

`Multiplicative` writes the additive split Cartan logarithm multiplicatively.
Tensor products with `ℂ` are complexifications of real Lie algebras.
Real scalars on the distinguished complex constituents are restricted scalars.
-/

noncomputable section

open Representation
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H G A M U E' H' G' A' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (IG : ModelWithCorners ℝ E H) [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup IG ∞ G]
  [AddCommGroup A] [Module ℝ A] [Group M]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
  (δ : Representation ℂ M U) (roots : Finset (A →ₗ[ℝ] ℝ)) (μ : Representation ℂ K U)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (IG' : ModelWithCorners ℝ E' H') [Group G'] [TopologicalSpace G']
  [ChartedSpace H' G'] [LieGroup IG' ∞ G']
  [AddCommGroup A'] [Module ℝ A'] [Group M']
  (B' K' : Subgroup G') (m' : B' →* M') (logA' : B' →* Multiplicative A')
  (δ' : Representation ℂ M' ℂ) (roots' : Finset (A' →ₗ[ℝ] ℝ))
  (μ' : Representation ℂ K' ℂ) (D : A' ≃ₗ[ℝ] A)

local instance ambientLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance ambientLieGroup' : LieGroup IG' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance ambientPrincipalAdd (ν : A →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG B K m logA δ roots ν).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _
local instance ambientPrincipalAdd' (η : A' →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries IG' B' K' m' logA' δ' roots' η).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

variable (hSection8 : (type_of% @theorem1324_unitarizable) →
    ∀ ν : A →ₗ[ℝ] ℂ,
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation
        (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) μ →
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries IG' B' K' m' logA' δ' roots'
          (ν.comp D.toLinearMap)).toRepresentation
        (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' δ' roots'
          (ν.comp D.toLinearMap)) μ')

include hSection8 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Theorem 1.4 at each complex parameter, relative to the admitted Section 8 reduction.
The Cartan transpose is injective by `parameterComparison_injective`.

Blueprint: unitary_shimura.classical_injection
-/
theorem theorem14 (ν : A →ₗ[ℝ] ℂ)
    (hν : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG B K m logA δ roots ν).toRepresentation
      (normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν) μ) :
    IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries IG' B' K' m' logA' δ' roots'
        (ν.comp D.toLinearMap)).toRepresentation
      (normalizedPrincipalSeriesLieAction IG' B' K' m' logA' δ' roots'
        (ν.comp D.toLinearMap)) μ' := by
  exact hSection8 (@theorem1324_unitarizable) ν hν

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.theorem14
