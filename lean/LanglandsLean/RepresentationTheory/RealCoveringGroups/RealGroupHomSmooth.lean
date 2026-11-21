import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas

/-!
# Smoothness of homomorphisms on real points

Home entry: `unitary_shimura.real_points_smooth_closed_embedding`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local instance groupHomOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance groupHomGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance groupHomTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance groupHomSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local instance groupHomCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left


/-- The homomorphism on real points induced by a morphism of real algebraic groups,
obtained by evaluating the group-valued Yoneda functor at the real point.
This auxiliary notation is deliberately unmarked. -/
abbrev realGroupHom {H G : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A morphism of smooth affine real algebraic groups induces a smooth homomorphism
on real points. -/
theorem realGroupHom_smooth {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (j : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom) := by
  let k := j.hom.hom.left
  let : k.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom j.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

end Langlands.RealCoveringGroups
