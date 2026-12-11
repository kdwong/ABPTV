import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteChartComparison
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinActualCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRootFamilyComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteForward
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassBaseIndependence

/-! The constituent equality on the original cover and its inducing extension. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "J" G:arg => 𝓘(ℝ, V G)
local notation "Lie[" G "]" => GroupLieAlgebra (J G) (S ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)
  (B₀ : Subobject G)

private local instance : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ (V G))
private local instance : IsAlgebraicGroup G.X.left (Spec R) :=
  { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
local notation "B" => subgroupSchemePoints G B₀ S
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "Kc" => C.preimage K
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ (Ac).subgroupOf N

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
theorem negates_original_splitCartan_lie
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    {nA : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    {a : LieSubalgebra ℝ Lie[G]}
    (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm)
    (hLie : IsSubgroupLieAlgebra (I := J G) (IS := 𝓘(ℝ, Fin nA → ℝ)) A a)
    (x : a) : mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G]) := by
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨P, hP, hT, hPB, hStable⟩ := exists_original_compatible_splitMaximalTorus G
    (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple)
    (show HasSplitMaximalTorus ℝ ℂ G from hG.hasSplitMaximalTorus) B₀ hB ϑ hϑ θ hθ hc
  have hA : A = subgroupSchemePoints G P S :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hStable
  letI : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hInv (x : A) : θ (x : S ⟶ G.X) = (x : S ⟶ G.X)⁻¹ := by
    let j := ((yonedaGrp.map P.arrow).app (op S)).hom
    have hRange : A = j.range := hA
    have hx : (x : S ⟶ G.X) ∈ j.range :=
      (congrArg (fun H : Subgroup (S ⟶ G.X) ↦ (x : S ⟶ G.X) ∈ H) hRange).mp x.property
    obtain ⟨p, hpPoint⟩ := hx
    have hθP := (cartanInvolution_inverts_splitCartan G P hP.1 hT ϑ hϑ θ hθ B hA).1
    rw [← hpPoint]
    change θ (p ≫ P.arrow.hom.hom) = (p ≫ P.arrow.hom.hom)⁻¹
    rw [hθ, Category.assoc, hθP, GrpObj.comp_inv]
  obtain ⟨v, hv⟩ := (subgroupLieAlgebraEquiv A hLie).surjective x
  have h := mfderiv_one_negates_image_of_inverts (A).subtype hLie.1 θ hs hInv v
  have hX := (subgroupLieAlgebraEquiv_apply A hLie v).symm.trans (congrArg Subtype.val hv)
  change mfderiv (J G) (J G) θ 1 (x : Lie[G]) = -(x : Lie[G])
  rwa [hX] at h

set_option backward.isDefEq.respectTransparency false in
theorem original_normalized_rotations_eq_or_reverse
    [IsKilling ℝ Lie[G]] {nA₁ nA₂ nK₁ nK₂ : ℕ}
    [ChartedSpace (Fin nA₁ → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA₁ → ℝ) ∞ A]
    [ChartedSpace (Fin nA₂ → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA₂ → ℝ) ∞ A]
    [ChartedSpace (Fin nK₁ → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK₁ → ℝ) ∞ Kc]
    [ChartedSpace (Fin nK₂ → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK₂ → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ₁ φ₂ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot₁ rot₂ : a.root → ℝ → Kc}
    (hNeg : ∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G]))
    (hR₁ : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK₁ → ℝ))
      (IA := 𝓘(ℝ, Fin nA₁ → ℝ)) C B K M θ hs hi a φ₁ rot₁)
    (hR₂ : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK₂ → ℝ))
      (IA := 𝓘(ℝ, Fin nA₂ → ℝ)) C B K M θ hs hi a φ₂ rot₂)
    (α : a.root) : (∀ t, rot₂ α t = rot₁ α t) ∨ ∀ t, rot₂ α t = rot₁ α (-t) := by
  letI := hR₁.2.2.2.2.1
  let IK₁ := 𝓘(ℝ, Fin nK₁ → ℝ)
  let IK₂ := 𝓘(ℝ, Fin nK₂ → ℝ)
  have hid : ContMDiff IK₂ IK₁ ∞ (MonoidHom.id Kc : Kc → Kc) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.id Kc) continuous_id
  let i := C.proj.comp (Kc).subtype
  letI : Finite i.ker := preimage_proj_comp_ker_finite C K
  let h₁ := (hR₁.2.2.2.2.2 α).1
  let h₂ := (hR₂.2.2.2.2.2 α).1
  let r₁ := (hR₁.2.2.2.2.2 α).2.1
  let r₂ := (hR₂.2.2.2.2.2 α).2.1
  have r₂' : IsNormalizedRootRotation (IG := J G) (IK := IK₁) i (φ₂ α) (rot₂ α) :=
    ⟨hid.comp r₂.1, r₂.2⟩
  have hGen := cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hs hi) hNeg α
    (φ₁ α) (φ₂ α) h₁.2.1 h₂.2.1 h₁.2.2.2.1 h₂.2.2.2.1 h₁.2.2.2.2.2 h₂.2.2.2.2.2
  exact (r₁.eq_or_reverse_of_generator_eq_or_eq_neg r₂' h₁.1 hGen).imp
    (fun h t ↦ congrFun h t) (fun h t ↦ congrFun h t)

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Existence and uniqueness of the compact extension in Proposition 5.2
hold for any normalized family on the prescribed Borel and cover. -/
theorem existsUnique_petite_inducing_extension_for_family
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    [IsKilling ℝ Lie[G]] {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (δ : FDRep ℂ Mc) (hps : IsPseudosphericalMType hR δ.ρ) :
    ∃! κ : Representation ℂ Kc δ,
      ∃ hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fin nK → ℝ)) inferInstance κ,
        κ.comp (coveredCartanInclusion hR) = δ.ρ ∧
          HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) := by
  have hNeg := negates_original_splitCartan_lie G ϑ hϑ θ hθ hc B₀ hG hB hs hi hR.2.2.2.1
  obtain ⟨nA', nK', cA', cK', hLA', hLK', _, a', ha', hs', hi', φ', rot', hR', hExt, _⟩ :=
    exists_original_pseudospherical_compact_extension G ϑ hϑ θ hθ hc C hp hG B₀ hB
  letI := cA'
  letI := cK'
  letI := hLA'
  letI := hLK'
  letI := ha'
  have hps' := (isPseudosphericalMType_iff_of_normalizedRootFamilies
    C B θ hs hi hNeg hR hR' δ.ρ).mp hps
  obtain ⟨κ, ⟨hκ, hRestr, _, hLevel⟩, hUnique⟩ :=
    hExt δ (inferInstance : Module.Finite ℂ δ) δ.ρ hps'
  have ha : a = a' := IsSubgroupLieAlgebra.eq_of_same_subgroup hR.2.2.2.1 hR'.2.2.2.1
  subst a'
  letI := hR.2.2.2.2.1
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let IK' := 𝓘(ℝ, Fin nK' → ℝ)
  let j := MonoidHom.id Kc
  have hj : ContMDiff IK IK' ∞ (j : Kc → Kc) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j continuous_id
  have hCurves := original_normalized_rotations_eq_or_reverse G θ C B₀ hNeg hR' hR
  have hInc : coveredCartanInclusion hR = coveredCartanInclusion hR' :=
    MonoidHom.ext fun x ↦ Subtype.ext rfl
  have hBound := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    (inferInstance : Module.Finite ℂ δ) κ hκ j hj id rot' rot
    (fun α ↦ (hR'.2.2.2.2.2 α).2.1.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.1)
    (fun α ↦ (hR'.2.2.2.2.2 α).2.1.2.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1)
    hCurves (1 / 2) hLevel
  refine ⟨κ.comp j, ⟨hκ.comp j hj, ?_, hBound⟩, ?_⟩
  · rw [show κ.comp j = κ from MonoidHom.comp_id _, hInc, hRestr]
  · rintro κ₂ ⟨hκ₂, hRestr₂, hLevel₂⟩
    have hj' : ContMDiff IK' IK ∞ (j : Kc → Kc) :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom j continuous_id
    have hCurves' := original_normalized_rotations_eq_or_reverse G θ C B₀ hNeg hR hR'
    have hBound₂ := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
      (inferInstance : Module.Finite ℂ δ) κ₂ hκ₂ j hj' id rot rot'
      (fun α ↦ (hR.2.2.2.2.2 α).2.1.1) (fun α ↦ (hR'.2.2.2.2.2 α).2.1.1)
      (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) (fun α ↦ (hR'.2.2.2.2.2 α).2.1.2.1)
      hCurves' (1 / 2) hLevel₂
    have hRestr₂' : (κ₂.comp j).comp (coveredCartanInclusion hR') = δ.ρ := by
      rw [show κ₂.comp j = κ₂ from MonoidHom.comp_id _, ← hInc, hRestr₂]
    haveI : Representation.IsIrreducible ((κ₂.comp j).comp (coveredCartanInclusion hR')) := by
      rw [hRestr₂']
      exact hps'.1
    have hIrr := isIrreducible_of_restriction (κ₂.comp j) (coveredCartanInclusion hR')
    have hEq := hUnique (κ₂.comp j) ⟨hκ₂.comp j hj', hRestr₂', hIrr, hBound₂⟩
    simpa only [j, MonoidHom.comp_id] using hEq

set_option maxHeartbeats 2500000 in
/-- Equality of the Weyl constituent sets on the prescribed original
cover, with the normalized quarter turns determining the Weyl map. -/
def OriginalCoveredPetiteConstituentEquality : Prop :=
  ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A)
    (cK : ChartedSpace (Fin nK → ℝ) Kc),
    letI := cA
    letI := cK
    let IA := 𝓘(ℝ, Fin nA → ℝ)
    let IK := 𝓘(ℝ, Fin nK → ℝ)
    ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kc) (hcK : CompactSpace Kc),
      letI := hLA
      letI := hLK
      letI := hcK
      ∃ hSimple : LieAlgebra.IsSimple ℝ Lie[G],
        letI := hSimple
        letI : IsKilling ℝ Lie[G] := inferInstance
        ∃ (a : LieSubalgebra ℝ Lie[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
          letI := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]) (rot : a.root → ℝ → Kc)
            (hR : IsNormalizedRootFamily (IG := J G) (IK := IK) (IA := IA)
              C B K M θ hs hi a φ rot),
            letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
            let Q := IsKilling.rootSystem a
            ∃ (w : W ≃* Q.weylGroup) (v : a.root → ↥N),
              (∀ α, (v α : E) = (rot α (Real.pi / 2) : E)) ∧
              (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) ∧
              ∀ (b : Q.Base) (δ : FDRep ℂ Mc), (preimageCover C M).IsGenuine δ.ρ →
                IsPseudosphericalMType hR δ.ρ →
                (∃ (κ : Representation ℂ Kc δ)
                  (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ),
                  κ.comp (coveredCartanInclusion hR) = δ.ρ ∧
                    HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2)) ∧
                (∀ (κ : Representation ℂ Kc δ)
                  (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
                  (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
                  HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) →
                  petiteWeylConstituents (IK := IK) Ac Kc (compactRootVectors hR) δ.ρ hδ =
                    petiteIrreducibleWeylTypes Ac Kc Q b w)

end Langlands.RealCoveringGroups
