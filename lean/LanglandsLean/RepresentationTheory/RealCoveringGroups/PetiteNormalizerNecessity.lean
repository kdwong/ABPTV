import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylDual
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationLieDifferential

/-! # Necessity of the petite Weyl condition -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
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
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

variable {V F : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Nontrivial F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

local instance petiteNecessityTensorRealModule : Module ℝ (V ⊗[ℂ] F) :=
  Module.restrictScalars ℝ ℂ _
local instance petiteNecessityTensorScalarTower : IsScalarTower ℝ ℂ (V ⊗[ℂ] F) :=
  IsScalarTower.restrictScalars ℝ ℂ _
attribute [local instance] LieRing.ofAssociativeRing

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a normalizer tensor representation admits a genuine petite
extension, its Weyl factor is petite.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem isPetiteWeylRepresentation_of_petite_normalizerTensor_extension
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    {N : Type*} [Group N] (D : Subgroup N) [D.Normal]
    (j : N →* Kₜ) (q : a.root → N) (hq : ∀ α, j (q α) = γ α (Real.pi / 2))
    (w : N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (σ : Representation ℂ (Q).weylGroup V) (μ₀ : Representation ℂ Kₜ F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ F) μ₀)
    (hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀)
    (hlev₀ : HasRepresentationLevelAtMost _ μ₀ hμ₀ (compactRootVectors hR) (1 / 2))
    (μ : Representation ℂ Kₜ (V ⊗[ℂ] F))
    (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ)
    (hgμ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (hlev : HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) 2)
    (hres : μ.comp j = normalizerTensorRepresentation D (μ₀.comp j) (σ.comp w.toMonoidHom)) :
    IsPetiteWeylRepresentation Q b σ := by
  let A (α : a.root) := μ₀ (γ α Real.pi)
  let Z := compactRootVectors hR
  let L := finiteRepresentationDifferential inferInstance μ hμ
  have hadd (α : a.root) := (hR.2.2.2.2.2 α).2.1.2.2.1
  have hA (α : a.root) : A α * A α = -1 := by
    change μ₀ (γ α Real.pi) * μ₀ (γ α Real.pi) = -1
    rw [← map_mul, ← hadd, ← two_mul, hZ]
    exact LinearMap.ext hg₀
  have hL (α : a.root) : L (Z α) =
      (A α).lTensor V * ((σ (weylGroup.ofIdx Q α)).rTensor F - (1 / 2 : ℂ) • 1) := by
    have hs : (QuotientGroup.mk (q α) : N ⧸ D) ^ 2 = 1 := by
      apply w.injective
      rw [map_pow, hw, pow_two, weylGroup.ofIdx_mul_self, map_one]
    have hg : μ (γ α (2 * Real.pi)) = -1 := by
      rw [hZ]
      exact LinearMap.ext hgμ
    have hγ := (hR.2.2.2.2.2 α).2.1
    have hh := petite_normalizerTensor_rotation_differential D j (σ.comp w.toMonoidHom)
      _ μ₀ hμ₀ _ μ hμ hres (γ α) hγ.1 hγ.2.1 (hadd α) (hperiod α)
      (hlev₀.2 α) (hlev.2 α) hg (hA α) (q α) (hq α) hs
    simpa only [L, Z, compactRootVectors, A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      hw] using hh
  have hlen' (α β : a.root) : form.form ((Q).root α) ((Q).root α) =
      form.form ((Q).root β) ((Q).root β) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen α β]
  have hempty := isEmpty_embeddedG2_of_equal_rootLengths Q form.toInvariantForm hlen'
  refine ⟨?_, fun S ↦ isEmptyElim S⟩
  intro α _ β _ hAdj
  have hOdd := (not_even_pairingIn_iff_areAdjacentRoots Q form.toInvariantForm hlen' α β).mpr hAdj
  have hAB := genuine_halfRotations_anticommute_of_odd_pairingIn
    hR hp hi ha ρ hρ hρi μ₀ hg₀ α β (hZ β) hOdd
  have hDouble : ⁅Z α, ⁅Z α, Z β⁆⁆ = -Z β :=
    ((compactRootBracket_and_doubleBracket_of_equal_rootLengths hR hp hi ha ρ hρ hρi
      form hlen α β).2 hOdd).2
  have hMap (X Y : 𝔨) : L ⁅X, Y⁆ = ⁅L X, L Y⁆ :=
    finiteRepresentationDifferential_map_lie inferInstance μ hμ X Y
  have hDoubleL : ⁅L (Z α), ⁅L (Z α), L (Z β)⁆⁆ = -(L (Z β)) := by
    rw [← hMap, ← hMap, hDouble, map_neg]
  apply (petite_compact_rankTwo_relation_iff_of_odd_pairingIn Q form.toInvariantForm hlen'
    σ α β hOdd (A α) (A β) (hA α) (hA β) hAB).mp
  rw [← hL α, ← hL β, hDoubleL, neg_add_cancel]

end Langlands.RealCoveringGroups

