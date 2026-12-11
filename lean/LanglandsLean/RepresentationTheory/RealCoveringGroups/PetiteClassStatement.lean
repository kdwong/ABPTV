import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteParametrization

/-! # Tensor characterization of the petite class bijection -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule CategoryTheory

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower

set_option quotPrecheck false

section ClassCorrespondence

variable {U EK HK η W : Type*} [Group U] [Group W]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {I : ModelWithCorners ℝ EK HK} (A K : Subgroup U)
  [TopologicalSpace K] [ChartedSpace HK K]

local notation "N₁" => K ⊓ Subgroup.normalizer A
local notation "D₁" => A.subgroupOf N₁
local notation "jM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "jN" => Subgroup.inclusion (inf_le_left : N₁ ≤ K)

-- Deliberately unmarked: these are the common tensor, isotypy, and multiplicity
-- conditions of the compact parametrization assertions.
open scoped MonoidAlgebra in
/-- The compact class correspondence with the inducing representations
specified by an object property of the category of finite Cartan representations. -/
def PetiteCompactClassCorrespondence (Z : η → GroupLieAlgebra I K)
    (w : (↥N₁ ⧸ D₁) ≃* W) (P : ObjectProperty (FDRep ℂ K))
    (selected : ObjectProperty (FDRep ℂ ↥(A ⊓ K)))
    (weyl : ObjectProperty (FDRep ℂ W)) : Prop :=
  let T (μ : P.FullSubcategory) (δ : selected.FullSubcategory) (σ : weyl.FullSubcategory) :=
    ∃ (μ₀ : Representation ℂ K δ.obj)
      (hs₀ : IsSmoothFiniteRepresentation (I := I) inferInstance μ₀),
      μ₀.comp jM = δ.obj.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs₀ Z (1 / 2) ∧
      Nonempty (Representation.Equiv
        (normalizerTensorRepresentation D₁ (μ₀.comp jN)
          ((Representation.dual σ.obj.ρ).comp w.toMonoidHom)) (μ.obj.ρ.comp jN))
  ∃ e : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃
      Quotient (isIsomorphicSetoid selected.FullSubcategory) ×
        Quotient (isIsomorphicSetoid weyl.FullSubcategory),
    (∀ μ, ∃ δ σ, T μ δ σ) ∧ (∀ δ σ, ∃ μ, T μ δ σ) ∧
    ∀ (μ : P.FullSubcategory) (δ : selected.FullSubcategory) (σ : weyl.FullSubcategory)
      (μ₀ : Representation ℂ K δ.obj)
      (hs₀ : IsSmoothFiniteRepresentation (I := I) inferInstance μ₀)
      (hδ : μ₀.comp jM = δ.obj.ρ),
      HasRepresentationLevelAtMost _ μ₀ hs₀ Z (1 / 2) →
      Nonempty (Representation.Equiv
        (normalizerTensorRepresentation D₁ (μ₀.comp jN)
          ((Representation.dual σ.obj.ρ).comp w.toMonoidHom)) (μ.obj.ρ.comp jN)) →
      e (Quotient.mk _ μ) = (Quotient.mk _ δ, Quotient.mk _ σ) ∧
      IsIsotypicOfType ℂ[↥(A ⊓ K)] (Representation.asModule (μ.obj.ρ.comp jM))
        (Representation.asModule δ.obj.ρ) ∧
      Nonempty ((compactMultiplicityRepresentation (A := A) (K := K) (μ := μ.obj.ρ) hδ).Equiv
        (σ.obj.ρ.comp w.toMonoidHom))

end ClassCorrespondence

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

open scoped MonoidAlgebra

local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "N" => Kₜ ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iM" => coveredCartanInclusion hR
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kₜ)

/-- The class bijection characterized by tensor restriction to the covering
normalizer, together with Cartan isotypy and the contravariant Weyl action. -/
def GenuinePetiteCompactParametrization (b : (Q).Base) (w : (↥N ⧸ D) ≃* (Q).weylGroup) : Prop :=
  PetiteCompactClassCorrespondence Ac Kₜ (compactRootVectors hR) w
    (fun μ ↦ (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ ∧
      Representation.IsIrreducible μ.ρ ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ,
        HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2)
    (genuinePseudosphericalCartanRepresentations hR)
    (fun σ ↦ Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ)

set_option synthInstance.maxHeartbeats 60000 in
/-- The tensor restriction relation determines the bijection on genuine
petite compact classes and gives the Cartan and contravariant Weyl actions.

Blueprint: unitary_shimura.genuine_petite_compact_parametrization
-/
theorem genuinePetiteCompactParametrization_of_normalizedRootFamily
    [Finite Mc] [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (q : a.root → ↥N) (hq : ∀ α, iN (q α) = γ α (Real.pi / 2))
    (hqgen : Subgroup.closure (Set.range q) = ⊤)
    (w : ↥N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (hHalf : ∀ (δ : FDRep ℂ Mc), IsPseudosphericalMType hR δ.ρ →
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs (compactRootVectors hR) (1 / 2)) :
    GenuinePetiteCompactParametrization hR b w :=
  exists_genuine_petite_compact_type_equiv hR hp hi hCartan ha ρ hρ hρi f hf hdf
    form hlen b hZ q hq hqgen w hw hHalf

end Langlands.RealCoveringGroups
