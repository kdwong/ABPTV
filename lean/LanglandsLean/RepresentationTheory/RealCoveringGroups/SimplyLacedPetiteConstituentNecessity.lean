import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredCompactGenuineness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducingMultiplicityTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTypeSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairSign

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
set_option maxHeartbeats 1600000 in
/-- Proposition 11.1 gives Proposition 12.11 for the fixed inducing type,
using the pseudospherical extension in Definition 10.5. -/
theorem isPetiteWeylRepresentation_of_genuineSimplyLacedOccurrence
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
    ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
      weylTypeMk Ac Kc σ hσ ∈ petiteWeylConstituents Ac Kc (compactRootVectors hR) δ.ρ hδ →
        IsPetiteWeylRepresentation Q b (σ.ρ.comp w.symm.toMonoidHom) := by
  classical
  letI := hδp.1
  obtain ⟨_, hclassForward, _, hcmp⟩ := hclass
  intro σ hσ hmem
  obtain ⟨μ, hs, hμi, hμp, f, hf⟩ := (weylTypeMk_mem_petiteWeylConstituents_iff
    Ac Kc Z δ.ρ hδ σ hσ).mp hmem
  obtain ⟨hμLevel, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff Ac Kc Z δ.ρ μ hs hμi).mp hμp
  have hBound := (hasCompactTypeLevelAtMost_mk Z 2 μ hs hμi).mp hμLevel
  letI := hμi
  have hg := compact_isGenuine_of_cartan_embedding C (borelThetaIntersection θ B)
    (cartanFixedSubgroup θ) μ.ρ δ.ρ hδg j hj
  obtain ⟨δ', σ', τ₀, ht, hres, hlev, hten⟩ :=
    hclassForward ⟨μ, hg, hμi, hs, hBound⟩
  obtain ⟨_, hiso, ⟨e⟩⟩ :=
    hcmp ⟨μ, hg, hμi, hs, hBound⟩ δ' σ' τ₀ ht hres hlev hten
  obtain ⟨eM⟩ := nonempty_representation_equiv_of_isotypic_of_injective hiso j hj
  have hres' : τ₀.comp iM = δ'.obj.ρ := hres
  have hrestr : Nonempty (Representation.Equiv (μ₀.comp iM) (τ₀.comp iM)) := by
    rw [hδ, hres']
    exact ⟨eM⟩
  obtain ⟨eK⟩ := (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hper
    inferInstance inferInstance μ₀ τ₀ hs₀ ht hlev₀ hlev).mpr hrestr
  let eMult : Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ)
      (σ'.obj.ρ.comp w.toMonoidHom) :=
    (compactMultiplicityRepresentationCongrInducing Ac Kc hδ hres (μ := μ.ρ) eK).trans e
  let g : IntertwiningMap σ.ρ (σ'.obj.ρ.comp w.toMonoidHom) :=
    eMult.toIntertwiningMap.comp f
  let jW : IntertwiningMap (σ.ρ.comp w.symm.toMonoidHom) σ'.obj.ρ := by
    refine ⟨g.toLinearMap, fun x ↦ ?_⟩
    have hg := g.isIntertwining' (w.symm x)
    change g.toLinearMap.comp (σ.ρ (w.symm x)) =
      (σ'.obj.ρ (w (w.symm x))).comp g.toLinearMap at hg
    exact hg.trans (congrArg (fun y ↦ (σ'.obj.ρ y).comp g.toLinearMap) (w.apply_symm_apply x))
  have hinj : Function.Injective jW := eMult.injective.comp hf
  exact IsPetiteWeylRepresentation.of_injectiveIntertwiner Q σ'.property.2 jW hinj

end Langlands.RealCoveringGroups
