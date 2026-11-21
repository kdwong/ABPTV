import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalCentralCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRootFamilyComparison

/-! # Central restriction on a prescribed normalized root family -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure originalGlobalCharactersAlgebraicGroup
  originalGlobalCharactersFinite originalGlobalCharactersSpinCliffordTopology

/-- The exclusions of corrected Lemma 5.1(1) for the topological real group.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
def HasNonexceptionalPseudosphericalCenter (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  (∀ n : ℕ, 1 ≤ n → ¬ Nonempty (G ≃ₜ* Matrix.symplecticGroup (Fin (2 * n)) ℝ)) ∧
  (∀ r : ℕ, 2 ≤ r → ¬ Nonempty (G ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ
      (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun _ : Fin r ↦ (-1 : ℝ))))))

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Corrected Lemma 5.1(1) applies to the genuine pseudospherical
Cartan classes of any prescribed normalized family on the same Borel.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem exists_original_central_character_bijection_for_normalizedRootFamily
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ S)] [IsKilling ℝ (Tangent G)]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (pt ⟶ G.X)))
    (hExc : HasNonexceptionalPseudosphericalCenter (pt ⟶ G.X))
    (hZ : Subgroup.center E ≤ C.preimage (compactCartanIntersection θ (subgroupSchemePoints G B pt)))
    {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ (subgroupSchemePoints G B pt))]
    [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ (subgroupSchemePoints G B pt))]
    [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hneg : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -x)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → C.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C (subgroupSchemePoints G B pt) (cartanFixedSubgroup θ)
      (compactCartanIntersection θ (subgroupSchemePoints G B pt)) θ hs hsi a φ rot) :
    let Mhat := C.preimage (compactCartanIntersection θ (subgroupSchemePoints G B pt))
    let D := genuinePseudosphericalCartanRepresentations hR
    ∃ eM : Quotient (isIsomorphicSetoid D.FullSubcategory) ≃
        {χ : Subgroup.center E →* ℂˣ | χ ⟨C.z, z_mem_center C⟩ = -1},
      ∀ (δ : D.FullSubcategory) (z : Subgroup.center E) (v : δ.obj),
        δ.obj.ρ (Subgroup.inclusion hZ z : Mhat) v = ((eM (Quotient.mk _ δ)).1 z : ℂ) • v := by
  intro Mhat D
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  have hData := exists_original_pseudospherical_global_central_character_bijection
    G ϑ hϑ θ hreal hc C hp hG B hB hExc.1 hExc.2
  change ∃ nA' : ℕ, _ at hData
  rcases hData with ⟨nA', nK', cA', cK', hCharts⟩
  let := cA'
  let := cK'
  rcases hCharts with ⟨hLA', hLK', hcomp', hCartan⟩
  let := hLA'
  let := hLK'
  let := hcomp'
  rcases hCartan with ⟨a', ha', hs', hsi', hRoots⟩
  let := ha'
  rcases hRoots with ⟨φ', rot', hR', j, e, hj, he⟩
  let P : ObjectProperty (FDRep ℂ Mhat) :=
    fun δ ↦ (preimageCover C M).IsGenuine δ.ρ ∧ IsPseudosphericalMType hR' δ.ρ
  have hDP : D = P := by
    funext δ
    have hi := isPseudosphericalMType_iff_of_normalizedRootFamilies C Q θ hs hsi hneg hR hR' δ.ρ
    exact propext ⟨fun h ↦ ⟨h.2, hi.mp h.1⟩, fun h ↦ ⟨hi.mpr h.2, h.1⟩⟩
  rw [hDP]
  refine ⟨e, fun δ z v ↦ ?_⟩
  have hz : (j z : Mhat) = Subgroup.inclusion hZ z := Subtype.ext (hj z)
  rw [← hz]
  exact he δ z v

end Langlands.RealCoveringGroups
