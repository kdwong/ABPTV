import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassEquality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredCompactGenuineness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteChartComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness

/-! # The Weyl constituents for the simply laced covering group -/

noncomputable section

open CategoryTheory LieAlgebra LieModule Representation RealCoveringGroup
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

private theorem exists_injective_intertwiningMap_of_source_eq
    {L U V : Type*} [Group L] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {r r' : Representation ℂ L U} {s : Representation ℂ L V}
    (h : r = r') (e : Representation.Equiv r s) :
    ∃ f : IntertwiningMap r' s, Function.Injective f := by
  subst r'
  exact ⟨e.toIntertwiningMap, e.injective⟩

attribute [local instance] complexModuleReal complexModuleScalarTower

section Correspondence

variable {F EF HF J ι X Y : Type*} [Group F] (Ac Kc : Subgroup F)
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  {I : ModelWithCorners ℝ EF HF}
  [TopologicalSpace Kc] [ChartedSpace HF Kc] [LieGroup I ∞ Kc] [CompactSpace Kc]
  [Fintype ι] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

local notation "M₁" => (Ac ⊓ Kc)
local notation "incM" => Subgroup.inclusion (inf_le_right : Ac ⊓ Kc ≤ Kc)
local notation "N₁" => Kc ⊓ Subgroup.normalizer (Ac : Set F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem constituents_of_correspondence [Finite ↥M₁] (Z : J → GroupLieAlgebra I Kc)
    (b : P.Base) (w : (↥N₁ ⧸ Ac.subgroupOf N₁) ≃* P.weylGroup)
    (genuine : ObjectProperty (FDRep ℂ Kc)) (selected : ObjectProperty (FDRep ℂ ↥M₁))
    (hclass : PetiteCompactClassCorrespondence Ac Kc Z w
      (fun μ ↦ genuine μ ∧ Representation.IsIrreducible μ.ρ ∧
        ∃ hs : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ,
           HasRepresentationLevelAtMost _ μ.ρ hs Z 2)
      selected (fun σ ↦ Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation P b σ.ρ))
    (δ : FDRep ℂ ↥M₁) [Representation.IsIrreducible δ.ρ] (hsel : selected δ)
    (μ₀ : Representation ℂ Kc δ) (hδ : μ₀.comp incM = δ.ρ)
    (hgen : ∀ μ : FDRep ℂ Kc, Representation.IsIrreducible μ.ρ →
      ∀ t : IntertwiningMap δ.ρ (μ.ρ.comp incM), Function.Injective t → genuine μ)
    (hext : ∀ (δ' : FDRep ℂ ↥M₁) (τ : Representation ℂ Kc δ')
      (ht : IsSmoothFiniteRepresentation (I := I) inferInstance τ),
      HasRepresentationLevelAtMost _ τ ht Z (1 / 2) →
      Nonempty (Representation.Equiv (μ₀.comp incM) (τ.comp incM)) → Nonempty (μ₀.Equiv τ)) :
    petiteWeylConstituents Ac Kc Z δ.ρ hδ = petiteIrreducibleWeylTypes Ac Kc P b w := by
  classical
  refine Exists.elim hclass fun _ classes ↦ ?_
  have hcmp := classes.2.2
  apply petiteWeylConstituents_eq_of_iff
  intro σ hσ
  constructor
  · intro hmem
    have he := (weylTypeMk_mem_petiteWeylConstituents_iff Ac Kc Z δ.ρ hδ σ hσ).mp hmem
    refine he.elim fun μ h ↦ h.elim fun hs h ↦ h.elim fun hμi h ↦ h.2.elim fun f hf ↦ ?_
    have hpμ := (compactTypeMk_mem_petiteCompactTypes_iff Ac Kc Z δ.ρ μ hs hμi).mp h.1
    refine hpμ.2.elim fun j hj ↦ ?_
    have hBound := (hasCompactTypeLevelAtMost_mk Z 2 μ hs hμi).mp hpμ.1
    have hg := hgen μ hμi j hj
    have hchoices := classes.1 ⟨μ, hg, hμi, hs, hBound⟩
    refine hchoices.elim fun δ' h ↦ h.elim fun σ' h ↦ h.elim fun τ₀ h ↦ h.elim fun ht h ↦ ?_
    have hres := h.1
    have hlev := h.2.1
    have comparison := hcmp ⟨μ, hg, hμi, hs, hBound⟩ δ' σ' τ₀ ht hres hlev h.2.2
    let e := Classical.choice comparison.2.2
    let eM := Classical.choice (nonempty_representation_equiv_of_isotypic_of_injective comparison.2.1 j hj)
    have hres' : τ₀.comp incM = δ'.obj.ρ := hres
    have hrestr : Nonempty (Representation.Equiv (μ₀.comp incM) (τ₀.comp incM)) := by
      rw [hδ, hres']
      exact ⟨eM⟩
    let eK := Classical.choice (hext _ τ₀ ht hlev hrestr)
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
    exact IsPetiteWeylRepresentation.of_injectiveIntertwiner P σ'.property.2 jW hinj
  · intro hσp
    letI := hσ
    let τ := FDRep.of (σ.ρ.comp w.symm.toMonoidHom)
    have hτi : Representation.IsIrreducible τ.ρ :=
      (irreducible_comp_surjective_iff w.symm.toMonoidHom w.symm.surjective σ.ρ).mpr hσ
    let D : selected.FullSubcategory := ⟨δ, hsel⟩
    refine (classes.2.1 D ⟨τ, hτi, hσp⟩).elim fun μ h ↦ h.elim fun τ₀ h ↦ h.elim fun ht h ↦ ?_
    have hres := h.1
    have hlev := h.2.1
    let e := Classical.choice (hcmp μ D ⟨τ, hτi, hσp⟩ τ₀ ht hres hlev h.2.2).2.2
    have hres' : τ₀.comp incM = δ.ρ := hres
    have hrestr : Nonempty (Representation.Equiv (μ₀.comp incM) (τ₀.comp incM)) := by
      rw [hδ, hres']
      exact ⟨Representation.Equiv.refl _⟩
    let eK := Classical.choice (hext _ τ₀ ht hlev hrestr)
    let eMult := (compactMultiplicityRepresentationCongrInducing
      Ac Kc hδ hres (μ := μ.obj.ρ) eK).trans e
    have heq : τ.ρ.comp w.toMonoidHom = σ.ρ :=
      MonoidHom.ext fun x ↦ congrArg σ.ρ (w.symm_apply_apply x)
    refine μ.property.2.2.elim fun hμs hμl ↦ ?_
    apply (weylTypeMk_mem_petiteWeylConstituents_iff_of_finite Ac Kc Z δ.ρ hδ σ hσ).mpr
    refine ⟨μ.obj, hμs, μ.property.2.1, hμl, ?_⟩
    exact exists_injective_intertwiningMap_of_source_eq
      (r := τ.ρ.comp w.toMonoidHom) (r' := σ.ρ)
      (s := compactMultiplicityRepresentation (μ := μ.obj.ρ) hδ) heq eMult.symm

end Correspondence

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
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
  letI := hδp.1
  letI : Finite ↥(Ac ⊓ Kc) := ‹Finite Mc›
  refine constituents_of_correspondence Ac Kc Q Z b w
    (fun μ ↦ (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ)
    (genuinePseudosphericalCartanRepresentations hR) hclass δ ⟨hδp, hδg⟩ μ₀ hδ ?_ ?_
  · intro μ hμ j hj
    exact compact_isGenuine_of_cartan_embedding C (borelThetaIntersection θ B)
      (cartanFixedSubgroup θ) μ.ρ δ.ρ hδg j hj
  · intro δ' τ ht hlev
    exact (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hper
      inferInstance inferInstance μ₀ τ hs₀ ht hlev₀ hlev).mpr

end Langlands.RealCoveringGroups
