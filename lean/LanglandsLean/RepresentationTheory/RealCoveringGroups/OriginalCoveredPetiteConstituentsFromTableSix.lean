import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimplyLacedPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalTypeCPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteCartanAlternatives

/-! Proposition 12.11 assuming Table 6 on the original type B cover. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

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
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ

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
set_option maxHeartbeats 4500000 in
/-- Proposition 11.1, Lemma 12.5, and Table 6 give the genuine constituent
equality on the prescribed Borel. -/
theorem originalCoveredPetiteConstituentEquality_of_classical_or_simplyLaced_of_tableSix
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hTableSix : ∀ n : ℕ, (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) →
      OriginalTypeBTableSix G θ C B₀ n) :
    letI : LieAlgebra.IsSimple ℝ Lie[G] :=
      isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
        (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
    letI : IsKilling ℝ Lie[G] := inferInstance
    ((∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
      (hs : ContMDiff (J G) (J G) ∞ θ) (hi : ContMDiff (J G) (J G) ∞ θ.symm),
      (∀ x : a, mulAutDifferential θ hs hi (x : Lie[G]) = -(x : Lie[G])) →
        ∀ i j : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j) ∨
     (∃ n : ℕ, Nonempty (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])) ∨
     (∃ n : ℕ, Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ))) →
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  intro ht
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : LieAlgebra.IsSimple ℝ Lie[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
  let hSimple : LieAlgebra.IsSimple ℝ Lie[G] := inferInstance
  unfold OriginalCoveredPetiteConstituentEquality
  rcases ht with hSL | ⟨n, ⟨eB⟩⟩ | ⟨n, ⟨eSp⟩⟩
  · obtain ⟨P, hP, hT, hPB, hPθ⟩ := exists_original_compatible_splitMaximalTorus G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple)
      (show HasSplitMaximalTorus ℝ ℂ G from hG.hasSplitMaximalTorus)
      B₀ hB ϑ hϑ θ hθ hc
    have hA : A = subgroupSchemePoints G P S :=
      borelThetaIntersection_geometricBorel_eq_stable_splitTorus G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hPθ
    obtain ⟨nA, nK, cA, cK, hData⟩ :=
      exists_original_simplyLaced_petiteWeylConstituents G P hP hT ϑ hϑ θ hθ B hA hc C hp hSL
    letI := cA
    letI := cK
    obtain ⟨hA', hK', hcomp, hCartanData⟩ := hData
    letI := hA'
    letI := hK'
    letI := hcomp
    obtain ⟨a, ha, hs, hi, hRootData⟩ := hCartanData
    letI := ha
    obtain ⟨φ, rot, hR, w, v, hv, hw, hEq⟩ := hRootData
    letI := hR.2.2.2.2.1
    refine ⟨nA, nK, cA, cK, hA', hK', hcomp, hSimple, a, ha, hs, hi, φ, rot, hR, w, v, hv, hw, ?_⟩
    intro b δ hg hd
    exact ⟨(existsUnique_petite_inducing_extension_for_family G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hd).exists,
      hEq b δ hg hd⟩
  · exact OriginalTypeBTableSix.constituentEquality G ϑ hϑ θ hθ hc C B₀ hp hG hB (hTableSix n eB)
  · exact exists_original_typeC_petiteWeylConstituents G C hp hG ϑ hϑ θ hθ hc B₀ hB n eSp

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The genuine constituent equality when one splitting Cartan negated
by the involution has classical or simply laced type. -/
theorem originalCoveredPetiteConstituentEquality_of_cartanType_of_tableSix
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hTableSix : ∀ n : ℕ, (typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) →
      OriginalTypeBTableSix G θ C B₀ n)
    (t : TauCeti.DynkinType)
    (hScope : t.IsSimplyLaced ∨ (∃ n : ℕ, t = .B (n + 2)) ∨ (∃ n : ℕ, t = .C (n + 1)))
    (hType :
      letI : LieAlgebra.IsSimple ℝ Lie[G] :=
        isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
          (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
      letI : IsKilling ℝ Lie[G] := inferInstance
      ∃ (a₀ : LieSubalgebra ℝ Lie[G]) (ha₀ : a₀.IsCartanSubalgebra)
        (htri₀ : IsTriangularizable ℝ a₀ Lie[G])
        (hs₀ : ContMDiff (J G) (J G) ∞ θ) (hi₀ : ContMDiff (J G) (J G) ∞ θ.symm),
        letI := ha₀
        letI := htri₀
        (∀ x : a₀, mulAutDifferential θ hs₀ hi₀ (x : Lie[G]) = -(x : Lie[G])) ∧
          ∃ b₀ : (IsKilling.rootSystem a₀).Base, TauCeti.HasCartanType (IsKilling.rootSystem a₀) b₀ t) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  exact originalCoveredPetiteConstituentEquality_of_classical_or_simplyLaced_of_tableSix
    G ϑ hϑ θ hθ hc C B₀ hp hG hB hTableSix
    (originalCoveredPetiteCartanAlternatives_of_cartanType G ϑ hϑ θ hθ hc C B₀ hp hG hB t hScope hType)


end Langlands.RealCoveringGroups
