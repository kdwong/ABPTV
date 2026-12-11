import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteChartComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness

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

private theorem exists_injective_intertwiningMap_of_source_eq
    {L U V : Type*} [Group L] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {r r' : Representation ℂ L U} {s : Representation ℂ L V}
    (h : r = r') (e : Representation.Equiv r s) :
    ∃ f : IntertwiningMap r' s, Function.Injective f := by
  subst r'
  exact ⟨e.toIntertwiningMap, e.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Proposition 11.1 gives Proposition 12.11 for the fixed inducing type,
using the pseudospherical extension in Definition 10.5. -/
theorem weylTypeMk_mem_genuineSimplyLacedPetiteConstituents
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
    ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
      IsPetiteWeylRepresentation Q b (σ.ρ.comp w.symm.toMonoidHom) →
        weylTypeMk Ac Kc σ hσ ∈ petiteWeylConstituents Ac Kc (compactRootVectors hR) δ.ρ hδ := by
  classical
  letI := hδp.1
  obtain ⟨_, hclassForward, hclassBackward, hcmp⟩ := hclass
  intro σ hσ hσp
  letI := hσ
  letI : Finite ↥(Ac ⊓ Kc) := ‹Finite Mc›
  let τ := FDRep.of (σ.ρ.comp w.symm.toMonoidHom)
  have hτi : Representation.IsIrreducible τ.ρ :=
    (irreducible_comp_surjective_iff w.symm.toMonoidHom w.symm.surjective σ.ρ).mpr hσ
  let D := (⟨δ, hδp, hδg⟩ :
    (genuinePseudosphericalCartanRepresentations hR).FullSubcategory)
  obtain ⟨μ, τ₀, ht, hres, hlev, hten⟩ := hclassBackward D ⟨τ, hτi, hσp⟩
  obtain ⟨_, _, ⟨e⟩⟩ := hcmp μ D ⟨τ, hτi, hσp⟩ τ₀ ht hres hlev hten
  have hres' : τ₀.comp iM = δ.ρ := hres
  have hrestr : Nonempty (Representation.Equiv (μ₀.comp iM) (τ₀.comp iM)) := by
    rw [hδ, hres']
    exact ⟨Representation.Equiv.refl _⟩
  obtain ⟨eK⟩ := (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hper
    inferInstance inferInstance μ₀ τ₀ hs₀ ht hlev₀ hlev).mpr hrestr
  have hSets := petiteWeylConstituents_eq_of_inducing_equiv
    (I := IK) Ac Kc Z hδ hres eK
  have heq : τ.ρ.comp w.toMonoidHom = σ.ρ :=
    MonoidHom.ext fun x ↦ congrArg σ.ρ (w.symm_apply_apply x)
  obtain ⟨_, hμi, hμs, hμl⟩ := μ.property
  have hOcc : weylTypeMk Ac Kc σ hσ ∈ petiteWeylConstituents Ac Kc Z δ.ρ hres := by
    apply (weylTypeMk_mem_petiteWeylConstituents_iff_of_finite Ac Kc Z δ.ρ hres σ hσ).mpr
    refine ⟨μ.obj, hμs, hμi, hμl, ?_⟩
    exact exists_injective_intertwiningMap_of_source_eq
      (r := τ.ρ.comp w.toMonoidHom) (r' := σ.ρ)
      (s := compactMultiplicityRepresentation (μ := μ.obj.ρ) hres) heq e.symm
  exact (congrArg (fun classes ↦ weylTypeMk Ac Kc σ hσ ∈ classes) hSets).mpr hOcc


end Langlands.RealCoveringGroups
