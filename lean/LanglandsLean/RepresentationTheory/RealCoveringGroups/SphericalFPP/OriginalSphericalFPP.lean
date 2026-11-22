import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport

/-! # The FPP assertion for the original normalized spherical principal series

For the prescribed Borel, compact subgroup, finite Cartan retraction and split
logarithm, spherical FPP says that each real dominant unitary spherical
parameter has every simple coroot pairing at most one. The unitarity predicate
is the existing SphericalPrincipalSeriesUnitarizable of the original normalized
principal series and its distinguished ordinary subquotient.

The definition states an assertion. SplitLinearFPP proves it from the
original split Cartan and the admitted Section 13 identities.

## Conversion glossary

`Multiplicative A` denotes the additive split Cartan space `A` regarded as a
multiplicative group, so that its logarithm is a group homomorphism from the
original parabolic subgroup. It does not change the Cartan space or its
parameter functionals. Complex tensor products are complexifications of the
original real Lie algebra or Cartan representation.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {G F A M : Type*} [Group G] [Group M] [TopologicalSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
  [AddCommGroup A] [Module ℝ A]

/-- For every real dominant parameter of the original spherical principal
series, unitarity of the distinguished constituent implies that its pairing
with each prescribed simple coroot belongs to [0,1]. The lower bound is the
dominance hypothesis. Existence or validity of this assertion is not included
in the definition.

Blueprint: unitary_shimura.spherical_fpp
-/
def SphericalFPP
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (simpleCoroots : Finset A) : Prop :=
  ∀ ν : A →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) →
    (∀ H ∈ simpleCoroots, 0 ≤ (ν H).re) →
    SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
    ∀ H ∈ simpleCoroots, (ν H).re ≤ 1

/-- A strict simple-coroot violation contradicts the FPP assertion for
the original spherical distinguished constituent. -/
theorem SphericalFPP.not_unitarizable
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (simpleCoroots : Finset A)
    (hFPP : SphericalFPP (F := F) B K m logA roots simpleCoroots)
    (ν : A →ₗ[ℝ] ℂ) (hreal : ∀ H, (ν H).im = 0)
    (hdom : ∀ H ∈ simpleCoroots, 0 ≤ (ν H).re)
    (H : A) (hH : H ∈ simpleCoroots) (hbad : 1 < (ν H).re) :
    ¬ SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν := by
  intro hu
  exact (not_le_of_gt hbad) (hFPP ν hreal hdom hu H hH)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.SphericalFPP
#print axioms Langlands.RealCoveringGroups.SphericalFPP.not_unitarizable
