import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassEquality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyLacedPetiteConstituentNecessity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimplyLacedPetiteConstituentRealization

/-! # The Weyl constituents for the simply laced covering group -/

noncomputable section

open CategoryTheory LieAlgebra LieModule Representation RealCoveringGroup
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : AlgebraicDoubleCover G E} {B : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "Kc" => C.preimage (cartanFixedSubgroup θ)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
set_option quotPrecheck false in
local notation "W" => ↥N ⧸ Subgroup.subgroupOf Ac N

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))] [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [IK.Boundaryless] [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage (cartanFixedSubgroup θ))] [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

private local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

variable [IsKilling ℝ (GroupLieAlgebra IG G)] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ))}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

local notation "Q" => IsKilling.rootSystem a
local notation "Z" => compactRootVectors hR
local notation "iM" => coveredCartanInclusion hR

private local instance (V : FDRep ℂ (C.preimage (cartanFixedSubgroup θ))) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ (C.preimage (cartanFixedSubgroup θ))) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ (C.preimage (compactCartanIntersection θ B))) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ (C.preimage (compactCartanIntersection θ B))) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- Proposition 11.1 gives Proposition 12.11 for the fixed inducing type,
using the pseudospherical extension in Definition 10.5. -/
theorem petiteWeylConstituents_eq_of_genuinePetiteCompactParametrization
    [Finite Mc]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kc).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (hper : ∀ α, γ α (4 * Real.pi) = 1)
    (b : (Q).Base) (w : W ≃* (Q).weylGroup)
    (hclass : GenuinePetiteCompactParametrization hR b w)
    (δ : FDRep ℂ Mc) (hδg : (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ)
    (hδp : IsPseudosphericalMType hR δ.ρ)
    (μ₀ : Representation ℂ Kc δ)
    (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
    (hδ : μ₀.comp iM = δ.ρ)
    (hlev₀ : HasRepresentationLevelAtMost _ μ₀ hs₀ Z (1 / 2)) :
    petiteWeylConstituents Ac Kc (compactRootVectors hR) δ.ρ hδ = petiteIrreducibleWeylTypes Ac Kc Q b w := by
  apply petiteWeylConstituents_eq_of_iff
  intro σ hσ
  exact ⟨isPetiteWeylRepresentation_of_genuineSimplyLacedOccurrence
      hR hp hi ha hper b w hclass δ hδg hδp μ₀ hs₀ hδ hlev₀ σ hσ,
    weylTypeMk_mem_genuineSimplyLacedPetiteConstituents
      hR hp hi ha hper b w hclass δ hδg hδp μ₀ hs₀ hδ hlev₀ σ hσ⟩

end Langlands.RealCoveringGroups
