import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieIdealExponentialSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-! # Connected semisimple reference groups for the spherical classification -/

noncomputable section

open LieAlgebra LieModule LieGroups RootPairing
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

private instance semisimpleReferenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance semisimpleReferenceFiniteModel
    {E X G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [FiniteDimensional ℝ E] : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local instance (priority := 2000) semisimpleReferenceMatrixTopology
    {ι : Type*} [Fintype ι] [DecidableEq ι] : TopologicalSpace (Matrix ι ι ℝ) :=
  let n : NormedAddCommGroup (Matrix ι ι ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance semisimpleReferenceMatrixComplete
    {ι : Type*} [Fintype ι] [DecidableEq ι] : CompleteSpace (Matrix ι ι ℝ) :=
  FiniteDimensional.complete ℝ _

set_option maxHeartbeats 2500000 in
/-- The two spherical assertions, with the prescribed quarter-turn
classes, for every normalized family on the same group and Cartan.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def HasSphericalPetiteClassificationForNormalizedRoots
    {E U S T G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace S] [TopologicalSpace T]
    {I : ModelWithCorners ℝ E S} {J : ModelWithCorners ℝ U T}
    [Group G] [TopologicalSpace G] [ChartedSpace S G] [LieGroup I ∞ G]
    [IsKilling ℝ (GroupLieAlgebra I G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
    (A K : Subgroup G) [ChartedSpace T K] [LieGroup J ∞ K] [CompactSpace K]
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm) : Prop :=
  let P := IsKilling.rootSystem a
  ∀ (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ GroupLieAlgebra I G),
    (∀ α, IsNormalizedRootHom (IC := J) a K.subtype θ hs hi α (φ α)) →
    ∀ (γ : a.root → ℝ → K)
      (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := J) K.subtype (φ α) (γ α)),
      ∃ (b : P.Base) (w : W[A, K] ≃* P.weylGroup) (v : a.root → N[A, K]),
        (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
        (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx P α) ∧
        SphericalPetiteClassification («I» := J) P b A K
          (fun α ↦ rootCompactGenerator («I» := J) (γ α) (hγ α).2.1) w

set_option maxHeartbeats 2500000 in
/-- A faithful connected reference group with its specified splitting Cartan,
compact fixed subgroup, and spherical classification for normalized families.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
structure SemisimplePetiteReference where
  G : Type
  E : Type
  V : Type
  [normE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [dimE : FiniteDimensional ℝ E]
  [completeE : CompleteSpace E]
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℝ V]
  [dimV : FiniteDimensional ℝ V]
  [completeV : CompleteSpace V]
  [group : Group G]
  [topology : TopologicalSpace G]
  [hausdorff : T2Space G]
  [connected : ConnectedSpace G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [killing : IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
  θ : MulAut G
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ
  smoothInv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm
  involutive : Function.Involutive θ
  K : Subgroup G
  fixed : cartanFixedSubgroup θ = K
  [chartsK : ChartedSpace V K]
  [lieK : LieGroup 𝓘(ℝ, V) ∞ K]
  [compactK : CompactSpace K]
  [connectedK : ConnectedSpace K]
  smoothK : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ K.subtype
  cartan : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)
  [isCartan : cartan.IsCartanSubalgebra]
  [isSplit : IsTriangularizable ℝ cartan (GroupLieAlgebra 𝓘(ℝ, E) G)]
  abelian : ∀ X Y : cartan, ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G),
    (Y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0
  negation : ∀ X : cartan, mulAutDifferential θ smooth smoothInv (X : GroupLieAlgebra 𝓘(ℝ, E) G) =
    -(X : GroupLieAlgebra 𝓘(ℝ, E) G)
  A : Subgroup G
  centralizer : A = Subgroup.centralizer (exponentialSubgroup (M := 𝓘(ℝ, E)) cartan.toSubmodule : Set G)
  [finiteCartan : Finite ↥(A ⊓ K)]
  [noEmbeddedG2 : IsEmpty (IsKilling.rootSystem cartan).EmbeddedG2]
  index : Type
  [indexFinite : Fintype index]
  [indexDecidable : DecidableEq index]
  matrix : G →* (Matrix index index ℝ)ˣ
  smoothMatrix : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix index index ℝ) ∞ matrix
  injectiveMatrix : Function.Injective matrix
  inverseTranspose : ∀ g, (matrix (θ g) : Matrix index index ℝ) =
    (↑((matrix g)⁻¹) : Matrix index index ℝ)ᵀ
  spherical : HasSphericalPetiteClassificationForNormalizedRoots
    («J» := 𝓘(ℝ, V)) cartan A K θ smooth smoothInv

attribute [instance] SemisimplePetiteReference.normE SemisimplePetiteReference.spaceE
  SemisimplePetiteReference.dimE SemisimplePetiteReference.completeE
  SemisimplePetiteReference.normV SemisimplePetiteReference.spaceV
  SemisimplePetiteReference.dimV SemisimplePetiteReference.completeV
  SemisimplePetiteReference.group SemisimplePetiteReference.topology SemisimplePetiteReference.hausdorff
  SemisimplePetiteReference.connected SemisimplePetiteReference.charts SemisimplePetiteReference.lie
  SemisimplePetiteReference.killing SemisimplePetiteReference.chartsK SemisimplePetiteReference.lieK
  SemisimplePetiteReference.compactK SemisimplePetiteReference.connectedK
  SemisimplePetiteReference.isCartan SemisimplePetiteReference.isSplit
  SemisimplePetiteReference.finiteCartan SemisimplePetiteReference.noEmbeddedG2
  SemisimplePetiteReference.indexFinite SemisimplePetiteReference.indexDecidable

private instance semisimpleReferenceTangentFinite (R : SemisimplePetiteReference) :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, R.E) R.G) :=
  inferInstanceAs (FiniteDimensional ℝ R.E)

end Langlands.RealCoveringGroups
