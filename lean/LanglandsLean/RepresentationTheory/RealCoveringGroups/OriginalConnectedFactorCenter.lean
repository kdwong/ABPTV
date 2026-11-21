import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents

/-! # The centre of the connected real points of an original split factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology LieGroups LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure originalRealLieSimplicityFinite

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The centre of the original real identity component is finite and lies
in the original compact subgroup restricted to that component. The
argument uses the centralizer of a regular split-Cartan exponential and
the original compact Cartan representatives of the components.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalConnectedFactor_center_finite_and_le_compact
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [LieModule.IsFaithful ℝ (Tangent G) (Tangent G)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hSplit : IsSplitTorus ℝ (P : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (B : Subgroup (pt ⟶ G.X)) [CompactSpace (cartanFixedSubgroup θ)]
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P pt)
    (hmeet : ∀ x : pt ⟶ G.X, ∃ y : compactCartanIntersection θ B,
      (y : pt ⟶ G.X) ∈ connectedComponent x) :
    let T := (P : Grp (Over S))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hSplit.smooth
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range = a.toSubmodule →
    ∀ (X : a), (∀ α : a.root, α.1 X ≠ 0) →
    let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
    let G₀ := Subgroup.connectedComponentOfOne (pt ⟶ G.X)
    Finite (Subgroup.center G₀) ∧
      Subgroup.center G₀ ≤ (cartanFixedSubgroup θ).comap G₀.subtype := by
  intro T _ _ _ j a _ _ ha X hX _ G₀
  let : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  let M := compactCartanIntersection θ B
  let A := subgroupSchemePoints G P pt
  let u : pt ⟶ G.X := lieGroupExp (I := Chart G) (X : Tangent G)
  have hC : Subgroup.centralizer ({u} : Set (pt ⟶ G.X)) = A := by
    rw [← subgroupSchemePoints_algebraicRealPointCentralizer G u]
    exact congrArg (fun Q : Subobject G ↦ subgroupSchemePoints G Q pt)
      (algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots P hP hSplit a ha X hX)
  have hu : u ∈ G₀ := by
    have hs : Continuous (fun t : ℝ ↦ lieGroupExp (I := Chart G) (t • (X : Tangent G))) :=
      (contMDiff_lieGroupExp_smul _).continuous
    have h1 : (1 : ℝ) ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    change u ∈ connectedComponent (1 : pt ⟶ G.X)
    simpa only [zero_smul, one_smul, lieGroupExp_zero] using hs.mapsTo_connectedComponent 0 h1
  have hMA : M ≤ A := by
    intro x hx
    change x ∈ subgroupSchemePoints G P pt
    rw [← hA]
    exact hx.1
  have hAS := exists_mul_identityComponent_of_meets_components A M hMA hmeet
  have hcenter (z : Subgroup.center G₀) : ((z : G₀) : pt ⟶ G.X) ∈ Subgroup.center (pt ⟶ G.X) := by
    have hz (s : G₀) : Commute (s : pt ⟶ G.X) ((z : G₀) : pt ⟶ G.X) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property s)
    have hzA : ((z : G₀) : pt ⟶ G.X) ∈ A := by
      rw [← hC, Subgroup.mem_centralizer_iff]
      intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      exact (hz ⟨u, hu⟩).eq
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨v, s, hvs⟩ := hAS g
    obtain ⟨vT, hvT⟩ : ∃ t : pt ⟶ T.X, j t = (v : pt ⟶ G.X) := v.property
    obtain ⟨zT, hzT⟩ : ∃ t : pt ⟶ T.X, j t = ((z : G₀) : pt ⟶ G.X) := hzA
    have hcomm : Commute (v : pt ⟶ G.X) ((z : G₀) : pt ⟶ G.X) := by
      rw [← hvT, ← hzT]
      exact (show Commute vT zT from realPoints_mul_comm T hSplit vT zT).map j
    rw [← hvs]
    exact (hcomm.mul_left (hz s)).eq
  have hZ := center_le_compactCartanIntersection_of_faithful_lie
    G ϑ hϑ θ hθ P hP hSplit B hA
    (center_le_splitTorus_points_of_regularCartan G P hP hSplit a ha X hX)
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP hSplit θ B hA).1
  let f (z : Subgroup.center G₀) : M := ⟨z, hZ (hcenter z)⟩
  refine ⟨Finite.of_injective f ?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : M ↦ (t : pt ⟶ G.X)) h
  · intro z hz
    exact (hZ (hcenter ⟨z, hz⟩)).2

end Langlands.RealCoveringGroups
