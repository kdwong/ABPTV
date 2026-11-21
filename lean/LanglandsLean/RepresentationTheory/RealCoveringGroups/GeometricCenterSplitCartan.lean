import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry

/-! # The center on test schemes lies in the original split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

local instance geometricCenterOver (G : Grp (Over Base)) : G.X.left.Over Base := ⟨G.X.hom⟩

local instance geometricCenterGrp (G : Grp (Over Base)) : GrpObj (G.X.left.asOver Base) :=
  G.grp

local instance geometricCenterTopology (G : Grp (Over Base)) :
    TopologicalSpace (RP G) := realPointsTopology G.X.left

local instance geometricCenterSmooth (G : Grp (Over Base)) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Base) := h

local instance geometricCenterCharts (G : Grp (Over Base)) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (RP G) :=
  realPointsChartedSpace G.X.left

local instance geometricCenterLieGroup (G : Grp (Over Base)) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (RP G) :=
  realPoints_lieGroup G.X.left

local instance geometricCenterT2 (G : Grp (Over Base)) [IsAffine G.X.left] : T2Space (RP G) :=
  realPoints_t2Space G.X.left

local instance geometricCenterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance geometricCenterFinite (G : Grp (Over Base)) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The center on every test scheme factors through the original split
torus when its Lie algebra contains the given regular split Cartan element.

Blueprint: unitary_shimura.geometric_center_split_cartan
-/
theorem center_le_splitTorus_points_on_testScheme
    (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over Base))) :
    let T := (P : Grp (Over Base))
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP
    letI : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth T.X.hom := hT.smooth
    let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
      ∀ U : Over Base, Subgroup.center (U ⟶ G.X) ≤ subgroupSchemePoints G P U := by
  dsimp only
  let T := (P : Grp (Over Base))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha H hreg U x hx
  have he := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots P hP hT a ha H hreg
  let s : RP G := lieGroupExp (I := Chart G) (H : Tangent G)
  change algebraicRealPointCentralizer G s = P at he
  rw [← he, algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  change x ≫ conjugationByRealPoint G.X.left s = x ≫ 𝟙 G.X
  rw [comp_conjugationByRealPoint, Category.comp_id,
    Subgroup.mem_center_iff.mp hx (realBaseStructureMap U ≫ s),
    mul_assoc, mul_inv_cancel, mul_one]

end Langlands.RealCoveringGroups
