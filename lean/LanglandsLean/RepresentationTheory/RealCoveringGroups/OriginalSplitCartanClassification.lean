import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanType
import Mathlib.Algebra.Lie.Weights.IsSimple
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

/-! # Classification of the splitting Cartans used in Lemma 5.1 -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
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
set_option maxHeartbeats 3000000 in
/-- The splitting Cartans negated by the original involution have a common
valid Dynkin type.

Blueprint: unitary_shimura.original_split_cartan_type
-/
theorem exists_original_common_antiFixed_cartan_type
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
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    ∃ t : TauCeti.DynkinType, t.Valid ∧
      ∀ (b : LieSubalgebra ℝ (Tangent G)) [b.IsCartanSubalgebra]
        [IsTriangularizable ℝ b (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
        (_ : ∀ x : b, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
        ∃ Δ : (IsKilling.rootSystem b).Base, TauCeti.HasCartanType (IsKilling.rootSystem b) Δ t := by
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
  obtain ⟨nA, nK, cA, cK, hLA, hLK, _, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, _⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  let : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial Q
  let : Nonempty a.root := by
    by_contra h
    let : IsEmpty a.root := not_nonempty_iff.mp h
    have hz := RootPairing.IsRootSystem.span_root_eq_top (P := Q)
    rw [Set.range_eq_empty, Submodule.span_empty] at hz
    exact bot_ne_top hz
  obtain ⟨Δ⟩ := Q.nonempty_base
  obtain ⟨t, ⟨htv, ht⟩, _⟩ := TauCeti.existsUnique_dynkinType Δ
  refine ⟨t, htv, ?_⟩
  intro b _ _ _ hs' hsi' hb
  exact exists_hasCartanType_of_original_antiFixedCartan G ϑ hϑ θ hθ hc hs' hsi'
    a b hneg hb Δ t ht

end Langlands.RealCoveringGroups
