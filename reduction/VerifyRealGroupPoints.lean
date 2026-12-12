import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
open Langlands.RealCoveringGroups
namespace RealGroupPointAgreement
open scoped Langlands.RealCoveringGroups.RealGroupPoints

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)

abbrev pointOver := fun Y => @RealGroupPoints.over Y
abbrev pointGroupObject := fun Y => @RealGroupPoints.groupObject Y
abbrev pointTopology := fun Y => @RealGroupPoints.topology Y
abbrev pointSmooth := fun Y => @RealGroupPoints.smooth Y
abbrev pointHausdorff := fun Y => @RealGroupPoints.hausdorff Y
abbrev pointTopologicalGroup := fun Y => @RealGroupPoints.topologicalGroup Y
abbrev pointCharts := fun Y => @RealGroupPoints.charts Y
abbrev pointLieGroup := fun Y => @RealGroupPoints.lieGroup Y

variable (Y : Grp (Over S))

example : pointOver (Y := Y) = (⟨Y.X.hom⟩ : Y.X.left.Over S) := rfl
example : pointGroupObject Y = (Y.grp : GrpObj (Y.X.left.asOver S)) := rfl
example : pointTopology Y = (realPointsTopology Y.X.left : TopologicalSpace (pt ⟶ Y.X)) := rfl
example [h : Smooth Y.X.hom] : pointSmooth Y = (h : Smooth (Y.X.left ↘ S)) := rfl
example [IsAffine Y.X.left] : pointHausdorff Y = (realPoints_t2Space Y.X.left : T2Space (pt ⟶ Y.X)) := rfl
example [IsAffine Y.X.left] : pointTopologicalGroup Y =
    (realPoints_isTopologicalGroup (G := Y.X.left) : IsTopologicalGroup (pt ⟶ Y.X)) := rfl
example [IsAffine Y.X.left] [Smooth Y.X.hom] : pointCharts Y =
    (realPointsChartedSpace Y.X.left : ChartedSpace (E Y) (pt ⟶ Y.X)) := rfl
example [IsAffine Y.X.left] [Smooth Y.X.hom] : pointLieGroup Y =
    (realPoints_lieGroup Y.X.left : LieGroup 𝓘(ℝ, E Y) ∞ (pt ⟶ Y.X)) := rfl

end RealGroupPointAgreement
