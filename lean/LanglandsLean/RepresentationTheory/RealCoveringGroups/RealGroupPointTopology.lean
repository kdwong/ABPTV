import LanglandsLean.AlgebraicGeometry.RealPoints

/-! # Real points of a real affine group scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups
export Langlands.AlgebraicGeometry (originalCompactComponentsOver)
namespace RealGroupPoints

/-- A group scheme over the real numbers. -/
abbrev SchemeGroup := Grp (Over (Spec (CommRingCat.of ℝ)))

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

attribute [scoped instance] originalCompactComponentsOver
scoped instance originalCompactComponentsGrpObj (G : SchemeGroup) : GrpObj (G.X.left.asOver S) := G.grp
scoped instance originalCompactComponentsTopology (G : SchemeGroup) : TopologicalSpace (pt ⟶ G.X) :=
  realPointsTopology G.X.left
scoped instance originalCompactComponentsT2 (G : SchemeGroup) [IsAffine G.X.left] : T2Space (pt ⟶ G.X) :=
  realPoints_t2Space G.X.left
local instance topologicalGroup (G : SchemeGroup) [IsAffine G.X.left] :
    IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)

end RealGroupPoints

export RealGroupPoints (originalCompactComponentsGrpObj
  originalCompactComponentsTopology originalCompactComponentsT2)

end Langlands.RealCoveringGroups
