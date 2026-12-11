import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes

/-!
# Petite compact types and their Weyl constituents

Home node: `unitary_shimura.petite_type_sets`.
ABPTV Definition 10.7 defines the set of petite compact types containing
the inducing type on restriction and the set of all irreducible constituents
of their Weyl multiplicity representations.

## Conversion glossary

The real scalar action on an `FDRep ℂ K` object is restriction of its given
complex scalar action. The compatible scalar tower is the existing
`IsScalarTower.restrictScalars`. Smoothness is expressed by
`IsSmoothFiniteRepresentation`.
-/

noncomputable section

open CategoryTheory Representation
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {G F : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  (A K : Subgroup G)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
set_option quotPrecheck false in
local notation "W" => ↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)

variable {EK HK ι : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace ↥K] [ChartedSpace HK ↥K] [LieGroup IK ∞ ↥K] [CompactSpace ↥K]

local instance petiteTypeRealModule (μ : FDRep ℂ K) : Module ℝ μ :=
  Module.restrictScalars ℝ ℂ μ
local instance petiteTypeScalarTower (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

variable (Z : ι → GroupLieAlgebra IK K) (δ : Representation ℂ ↥(A ⊓ K) F)

/-- The set `Σ_K` of petite compact types whose restriction contains `δ`.
The family `Z` consists of the normalized compact root vectors.

Blueprint: unitary_shimura.petite_type_sets
-/
def petiteCompactTypes : Set (CompactType (I := IK) (K := K)) :=
  {τ | HasCompactTypeLevelAtMost Z 2 τ ∧
    ∃ (μ : FDRep ℂ K)
      (hs : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ μ) μ.ρ)
      (hi : Representation.IsIrreducible μ.ρ),
      compactTypeMk μ hs hi = τ ∧
      ∃ f : IntertwiningMap δ (μ.ρ.comp iM), Function.Injective f}

private def restrictCompactIntertwiner {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {μ : Representation ℂ K V} {υ : Representation ℂ K U}
    (f : IntertwiningMap μ υ) : IntertwiningMap (μ.comp iM) (υ.comp iM) where
  toLinearMap := f.toLinearMap
  isIntertwining' m := f.isIntertwining' (iM m)

/-- Membership in `Σ_K` may be tested on any smooth irreducible representative.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem compactTypeMk_mem_petiteCompactTypes_iff (μ : FDRep ℂ K)
    (hs : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ μ) μ.ρ)
    (hi : Representation.IsIrreducible μ.ρ) :
    compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z δ ↔
      HasCompactTypeLevelAtMost Z 2 (compactTypeMk μ hs hi) ∧
        ∃ f : IntertwiningMap δ (μ.ρ.comp iM), Function.Injective f := by
  constructor
  · rintro ⟨h, υ, hυs, hυi, hυ, f, hf⟩
    obtain ⟨e⟩ := (compactTypeMk_eq_iff υ μ hυs hυi hs hi).mp hυ
    let E : Representation.Equiv υ.ρ μ.ρ := representationEquivOfFDRepIso e
    exact ⟨h, (restrictCompactIntertwiner A K E.toIntertwiningMap).comp f, E.injective.comp hf⟩
  · rintro ⟨h, f, hf⟩
    exact ⟨h, μ, hs, hi, rfl, f, hf⟩

private def irreducibleWeylRepresentations : ObjectProperty (FDRep ℂ W) :=
  fun σ ↦ Representation.IsIrreducible σ.ρ

/-- The set of isomorphism classes of irreducible complex representations
of the compact normalizer quotient.

Blueprint: unitary_shimura.petite_type_sets
-/
def WeylType :=
  Quotient (isIsomorphicSetoid (irreducibleWeylRepresentations A K).FullSubcategory)

/-- The class of the given irreducible Weyl representation.

Blueprint: unitary_shimura.petite_type_sets
-/
def weylTypeMk (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ) : WeylType A K :=
  Quotient.mk _ ⟨σ, hσ⟩

variable {μ₀ : Representation ℂ K F}
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

/-- The set `Σ_W` in (10.8). Its elements are the irreducible Weyl classes
which occur as subrepresentations of the multiplicity representation
of some compact type in `Σ_K`.

Blueprint: unitary_shimura.petite_type_sets
-/
def petiteWeylConstituents : Set (WeylType A K) :=
  {s | ∃ (μ : FDRep ℂ K)
      (hs : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ μ) μ.ρ)
      (hi : Representation.IsIrreducible μ.ρ),
      compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z δ ∧
        ∃ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
          weylTypeMk A K σ hσ = s ∧
            ∃ f : IntertwiningMap σ.ρ (compactMultiplicityRepresentation (μ := μ.ρ) hδ),
              Function.Injective f}

/-- Membership in `Σ_W` may be tested on any representative of the irreducible
Weyl class.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem weylTypeMk_mem_petiteWeylConstituents_iff
    (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ) :
    weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
      ∃ (μ : FDRep ℂ K)
        (hs : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ μ) μ.ρ)
        (hi : Representation.IsIrreducible μ.ρ),
        compactTypeMk μ hs hi ∈ petiteCompactTypes A K Z δ ∧
          ∃ f : IntertwiningMap σ.ρ (compactMultiplicityRepresentation (μ := μ.ρ) hδ),
            Function.Injective f := by
  constructor
  · rintro ⟨μ, hs, hi, hμ, σ', hσ', heq, f, hf⟩
    obtain ⟨e⟩ := Quotient.exact heq
    let E : Representation.Equiv σ'.ρ σ.ρ :=
      representationEquivOfFDRepIso ((irreducibleWeylRepresentations A K).ι.mapIso e)
    exact ⟨μ, hs, hi, hμ, f.comp E.symm.toIntertwiningMap, hf.comp E.symm.injective⟩
  · rintro ⟨μ, hs, hi, hμ, f, hf⟩
    exact ⟨μ, hs, hi, hμ, σ, hσ, rfl, f, hf⟩

omit [TopologicalSpace ↥K] [CompactSpace ↥K] in
/-- An irreducible Weyl representation occurs for either of two isomorphic
compact representatives if and only if it occurs for the other.

Blueprint: unitary_shimura.petite_type_sets
-/
theorem weylOccurrence_iff_of_compactIso {μ υ : FDRep ℂ K} (e : μ ≅ υ)
    (σ : FDRep ℂ W) :
    (∃ f : IntertwiningMap σ.ρ (compactMultiplicityRepresentation (μ := μ.ρ) hδ),
      Function.Injective f) ↔
    (∃ f : IntertwiningMap σ.ρ (compactMultiplicityRepresentation (μ := υ.ρ) hδ),
      Function.Injective f) := by
  let e' : Representation.Equiv μ.ρ υ.ρ := representationEquivOfFDRepIso e
  let E := compactMultiplicityRepresentationCongr hδ e'
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨E.toIntertwiningMap.comp f, E.injective.comp hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨E.symm.toIntertwiningMap.comp f, E.symm.injective.comp hf⟩⟩

section CoveringGroup

variable {EG HG G₀ E EK₀ HK₀ EA HA : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace HG G₀] [LieGroup IG ∞ G₀]
  [Group E] [TopologicalSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover G₀ E) (B : Subgroup G₀) (θ : MulAut G₀)
  (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)
local notation "Ã[" c "," t "," b "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (borelThetaIntersection t b)
local notation "M̃[" c "," t "," b "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (compactCartanIntersection t b)

variable [NormedAddCommGroup EK₀] [NormedSpace ℝ EK₀] [TopologicalSpace HK₀]
  {IK₀ : ModelWithCorners ℝ EK₀ HK₀} [ChartedSpace HK₀ K̃[C, θ]] [LieGroup IK₀ ∞ K̃[C, θ]]
  [CompactSpace K̃[C, θ]]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA] [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

open LieAlgebra LieModule

local instance petiteTypeLieGroupRegularity : LieGroup IG (minSmoothness ℝ 3) G₀ :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance petiteTypeFiniteDimensional : FiniteDimensional ℝ (GroupLieAlgebra IG G₀) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G₀)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G₀}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK₀) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)
  (δ : Representation ℂ M̃[C, θ, B] F)

/-- The set `Σ_K̃(G̃,δ)` for the Cartan `A = B ∩ θ(B)` and the normalized
compact root vectors of the covering group.

Blueprint: unitary_shimura.petite_type_sets
-/
abbrev coveredPetiteCompactTypes : Set (CompactType (I := IK₀) (K := K̃[C, θ])) :=
  petiteCompactTypes Ã[C, θ, B] K̃[C, θ] (compactRootVectors hR) δ

/-- The set `Σ_W(G̃,δ)` for the actual covering normalizer and the given
pseudospherical extension `μ₀` of `δ`.

Blueprint: unitary_shimura.petite_type_sets
-/
abbrev coveredPetiteWeylConstituents {μ₀ : Representation ℂ K̃[C, θ] F}
    (hδ : μ₀.comp
      (Subgroup.inclusion (inf_le_right : Ã[C, θ, B] ⊓ K̃[C, θ] ≤ K̃[C, θ])) = δ) :
    Set (WeylType Ã[C, θ, B] K̃[C, θ]) :=
  petiteWeylConstituents Ã[C, θ, B] K̃[C, θ] (compactRootVectors hR) δ hδ

end CoveringGroup

end Langlands.RealCoveringGroups
