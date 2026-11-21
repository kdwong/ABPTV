import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteParametrization

/-! # Tensor characterization of the petite class bijection -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule CategoryTheory

namespace Langlands.RealCoveringGroups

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

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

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
set_option quotPrecheck false

local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "N" => Kₜ ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iM" => coveredCartanInclusion hR
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kₜ)

local instance petiteClassStatementRealModule {H : Type*} [Group H] (V : FDRep ℂ H) :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance petiteClassStatementScalarTower {H : Type*} [Group H] (V : FDRep ℂ H) :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The class bijection characterized by tensor restriction to the covering
normalizer, together with Cartan isotypy and the contravariant Weyl action. -/
def GenuinePetiteCompactParametrization (b : (Q).Base) (w : (↥N ⧸ D) ≃* (Q).weylGroup) : Prop :=
    let P : ObjectProperty (FDRep ℂ Kₜ) := fun μ ↦
      (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ ∧
      Representation.IsIrreducible μ.ρ ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ,
        HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2
    let A := genuinePseudosphericalCartanRepresentations hR
    let W : ObjectProperty (FDRep ℂ (Q).weylGroup) := fun σ ↦
      Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ
    let T (μ : P.FullSubcategory) (δ : A.FullSubcategory) (σ : W.FullSubcategory) :=
      ∃ (μ₀ : Representation ℂ Kₜ δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.obj.ρ ∧
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN))
    ∃ e : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃
        Quotient (isIsomorphicSetoid A.FullSubcategory) × Quotient (isIsomorphicSetoid W.FullSubcategory),
      (∀ μ, ∃ δ σ, T μ δ σ) ∧ (∀ δ σ, ∃ μ, T μ δ σ) ∧
      ∀ (μ : P.FullSubcategory) (δ : A.FullSubcategory) (σ : W.FullSubcategory)
        (μ₀ : Representation ℂ Kₜ δ.obj) (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
        (hδ : μ₀.comp iM = δ.obj.ρ),
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) →
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual σ.obj.ρ).comp w.toMonoidHom))
          (μ.obj.ρ.comp iN)) →
        e (Quotient.mk _ μ) = (Quotient.mk _ δ, Quotient.mk _ σ) ∧
        IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.obj.ρ.comp iM))
          (Representation.asModule δ.obj.ρ) ∧
        Nonempty ((compactMultiplicityRepresentation (A := Ac) (K := Kₜ) (μ := μ.obj.ρ) hδ).Equiv
          (σ.obj.ρ.comp w.toMonoidHom))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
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
