import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas

/-! # Lie group of real points of a smooth affine group scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups
namespace RealGroupPoints

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)

scoped instance originalCompactComponentsSmooth (G : SchemeGroup) [h : Smooth G.X.hom] : Smooth (G.X.left ↘ S) := h
/-- Smoothness of the given structure morphism, written in the category over the base. -/
theorem smoothHom (G : SchemeGroup) [h : Smooth (G.X.left ↘ S)] : Smooth G.X.hom := h

scoped instance originalCompactComponentsCharted (G : SchemeGroup) [IsAffine G.X.left] [Smooth G.X.hom] :
    ChartedSpace (E G) (pt ⟶ G.X) := realPointsChartedSpace G.X.left
scoped instance originalCompactComponentsLieGroup (G : SchemeGroup) [IsAffine G.X.left] [Smooth G.X.hom] :
    LieGroup 𝓘(ℝ, E G) ∞ (pt ⟶ G.X) := realPoints_lieGroup G.X.left

end RealGroupPoints

export RealGroupPoints (originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup)

end Langlands.RealCoveringGroups
