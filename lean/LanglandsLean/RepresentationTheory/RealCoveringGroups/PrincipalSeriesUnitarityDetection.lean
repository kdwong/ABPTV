import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactUnitarityDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

/-!
# Detection of unitarity for the original principal series

The home entry is `unitary_shimura.unitarity_detection` (ABPTV Definition 13.11).
Fix an inducing type `δ` and its distinguished compact extension `μ`.
Detection quantifies over all complex parameters and all normalized invariant
Hermitian forms on the existing distinguished ordinary subquotient of the
existing normalized principal series. In the pseudospherical setting these
are precisely the constituents in Definition 13.11. The definitions also make
sense for other inducing types with a distinguished compact extension.

No existence assertion is included in the definition: the distinguished
subquotient is supplied by Definition 5.5 and its existence theorem, and a
Hermitian constituent is specified by its nondegenerate invariant form.
The negative-witness comparison states its positivity hypothesis explicitly.
No detection assertion for classical groups is assumed here.

## Conversion glossary

`Multiplicative A` expresses the split logarithm as a homomorphism from a
multiplicatively written inducing group to the additive split Cartan algebra.
Real scalar actions on the ordinary quotient restrict its complex scalars.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

open Representation
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G A M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (IG : ModelWithCorners ℝ E H) [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup IG ∞ G] [AddCommGroup A] [Module ℝ A] [Group M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
  (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
  (δ : Representation ℂ M W) (roots : Finset (A →ₗ[ℝ] ℝ))
  (μ : Representation ℂ K W)

local instance detectionLieGroup : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "P(" ν ")" => normalizedPrincipalSeries IG B K m logA δ roots ν
local notation "d(" ν ")" => normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν

local instance detectionInducedAddCommGroup (ν : A →ₗ[ℝ] ℂ) :
    AddCommGroup P(ν).toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- A family detects unitarity for the fixed inducing type and distinguished
compact extension if every Hermitian distinguished constituent is unitarizable
exactly when its normalized invariant form is nonnegative on that family.
Every complex parameter is included, and no choice of form is made.

Blueprint: unitary_shimura.unitarity_detection
-/
def DetectsUnitarity (F : Set (FDRep ℂ K)) : Prop :=
  ∀ (ν : A →ₗ[ℝ] ℂ)
    (hJ : HasDistinguishedJointTypeSubquotient μ P(ν).toRepresentation d(ν)),
    let X := distinguishedJointRepresentation hJ
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let π := X.compactAction
    let σ := realLieAction X.lieAction
    ∀ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ, IsNormalizedHermitianForm μ π σ b →
      (IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily F π b)

/-- The spherical condition is detection for the trivial inducing character,
with the trivial compact representation as distinguished type.

Blueprint: unitary_shimura.unitarity_detection
-/
def DetectsSphericalUnitarity {M : Type*} [Group M]
    (m : B →* M) (F : Set (FDRep ℂ K)) : Prop :=
  DetectsUnitarity IG B K m logA (Representation.trivial ℂ M ℂ) roots
    (Representation.trivial ℂ K ℂ) F

/-- The spherical predicate is literally the trivial-character specialization.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem detectsSphericalUnitarity_iff {M : Type*} [Group M]
    (m : B →* M) (F : Set (FDRep ℂ K)) :
    DetectsSphericalUnitarity IG B K logA roots m F ↔
      DetectsUnitarity IG B K m logA (Representation.trivial ℂ M ℂ) roots
        (Representation.trivial ℂ K ℂ) F := Iff.rfl

/-- Detection applies to each actual distinguished quotient and normalized
invariant form, including quotients at reducibility parameters.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem DetectsUnitarity.unitarizable_iff {F : Set (FDRep ℂ K)}
    (hF : DetectsUnitarity IG B K m logA δ roots μ F)
    (ν : A →ₗ[ℝ] ℂ)
    (hJ : HasDistinguishedJointTypeSubquotient μ P(ν).toRepresentation d(ν)) :
    let X := distinguishedJointRepresentation hJ
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let π := X.compactAction
    let σ := realLieAction X.lieAction
    ∀ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ, IsNormalizedHermitianForm μ π σ b →
      (IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily F π b) :=
  hF ν hJ

/-- Every detecting family exhibits a strictly negative vector on a
designated compact isotypic subspace of each nonunitarizable Hermitian
distinguished constituent.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem DetectsUnitarity.exists_negative {F : Set (FDRep ℂ K)}
    (hF : DetectsUnitarity IG B K m logA δ roots μ F)
    (ν : A →ₗ[ℝ] ℂ)
    (hJ : HasDistinguishedJointTypeSubquotient μ P(ν).toRepresentation d(ν)) :
    let X := distinguishedJointRepresentation hJ
    let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
    let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
    let π := X.compactAction
    let σ := realLieAction X.lieAction
    ∀ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ, IsNormalizedHermitianForm μ π σ b →
      ¬ IsUnitarizable π σ →
        ∃ τ ∈ F, ∃ v ∈ (⨆ j : IntertwiningMap τ.ρ π, j.toLinearMap.range),
          (b v v).re < 0 := by
  intro X instReal instTower π σ b hb hn
  exact (not_isNonnegativeOnCompactFamily_iff F π b).mp
    (fun hp ↦ hn ((hF ν hJ b hb).mpr hp))

/-- If normalized forms on unitarizable constituents are nonnegative,
the negative-vector condition is equivalent to detection. This hypothesis
is explicit; it is not attributed to Theorem 13.10 at complex parameters.

Blueprint: unitary_shimura.unitarity_detection
-/
theorem detectsUnitarity_iff_negative
    (F : Set (FDRep ℂ K))
    (hpositive : ∀ (ν : A →ₗ[ℝ] ℂ)
      (hJ : HasDistinguishedJointTypeSubquotient μ P(ν).toRepresentation d(ν)),
      let X := distinguishedJointRepresentation hJ
      let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
      let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
      let π := X.compactAction
      let σ := realLieAction X.lieAction
      ∀ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ, IsNormalizedHermitianForm μ π σ b →
        IsUnitarizable π σ → IsNonnegativeOnCompactFamily Set.univ π b) :
    DetectsUnitarity IG B K m logA δ roots μ F ↔
      ∀ (ν : A →ₗ[ℝ] ℂ)
        (hJ : HasDistinguishedJointTypeSubquotient μ P(ν).toRepresentation d(ν)),
        let X := distinguishedJointRepresentation hJ
        let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
        let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
        let π := X.compactAction
        let σ := realLieAction X.lieAction
        ∀ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ, IsNormalizedHermitianForm μ π σ b →
          ¬ IsUnitarizable π σ →
            ∃ τ ∈ F, ∃ v ∈ (⨆ j : IntertwiningMap τ.ρ π, j.toLinearMap.range),
              (b v v).re < 0 := by
  constructor
  · intro h ν hJ X instReal instTower π σ b hb
    exact h.exists_negative IG B K m logA δ roots μ ν hJ b hb
  · intro h ν hJ X instReal instTower π σ b hb
    exact (unitarizable_iff_nonnegative_iff_negative_witness F _ _ b
      (hpositive ν hJ b hb)).mpr (h ν hJ b hb)

end Langlands.RealCoveringGroups
