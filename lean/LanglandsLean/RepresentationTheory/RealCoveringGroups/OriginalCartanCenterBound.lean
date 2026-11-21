import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricCenterCartanBound
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter

/-! # The original center bound for Cartan determinant two -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
  originalGlobalCharactersAlgebraicGroup originalGlobalCharactersFinite

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- In the original Section 5 setting, a common Cartan type of determinant
two gives a splitting Cartan of that type and bounds the complex center.

Blueprint: unitary_shimura.original_cartan_center_bound
-/
theorem exists_original_antiFixed_cartan_and_card_complexCenter_le_two
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hdetType : t.cartanMatrix.det = 2)
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :
    ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a (Tangent G)) (hsl : LieAlgebra.IsSimple ℝ (Tangent G)),
      letI := ha
      letI := htri
      letI := hsl
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b t ∧
        Finite (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ∧
        Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ≤ 2 := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  let B := subgroupSchemePoints G B₀ S
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let TT := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine TT.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth TT.X.hom := hSplit.smooth
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, eA, heA, hχd, hcd, hgen⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := ha
  let := hrad
  letI htri := hR.2.2.2.2.1
  letI hsl := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  obtain ⟨b, hb⟩ := hType a hs hsi hneg
  have hdet : b.cartanMatrix.det = 2 := by
    rw [Langlands.RootData.det_cartanMatrix_eq_of_hasCartanType Q b t hb, hdetType]
  have hX (α : a.root) : ∃ X : Tangent G, X ≠ 0 ∧
      IsAlgebraicAdjointWeight G.X.left TT.X.left T.arrow.hom.hom.left (χ α) X :=
    ⟨φ α sl2E, (sl2Hom_imageTriple (φ α) ((hR.2.2.2.2.2 α).1.2.1)).e_ne_zero, (hχ α).2⟩
  obtain ⟨hfin, hcard⟩ := finite_and_card_complexCenter_le_of_cartanDet G T hT.1 hSplit
    a eA heA χ c hχd hcd hX b (by rw [hdet]; norm_num) (by rw [hdet]; decide)
  rw [hdet] at hcard
  exact ⟨a, ha, htri, hsl, b, hb, hfin, hcard⟩

end Langlands.RealCoveringGroups
