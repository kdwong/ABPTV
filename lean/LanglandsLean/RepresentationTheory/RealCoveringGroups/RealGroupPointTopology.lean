import LanglandsLean.AlgebraicGeometry.RealPoints

/-! # Real points of a real affine group scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups.RealGroupPoints

/-- A group scheme over the real numbers. -/
abbrev SchemeGroup := Grp (Over (Spec (CommRingCat.of ℝ)))

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

scoped instance over (G : SchemeGroup) : G.X.left.Over S := ⟨G.X.hom⟩
scoped instance groupObject (G : SchemeGroup) : GrpObj (G.X.left.asOver S) := G.grp
scoped instance topology (G : SchemeGroup) : TopologicalSpace (pt ⟶ G.X) :=
  realPointsTopology G.X.left
scoped instance hausdorff (G : SchemeGroup) [IsAffine G.X.left] : T2Space (pt ⟶ G.X) :=
  realPoints_t2Space G.X.left
scoped instance topologicalGroup (G : SchemeGroup) [IsAffine G.X.left] :
    IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)

end Langlands.RealCoveringGroups.RealGroupPoints
