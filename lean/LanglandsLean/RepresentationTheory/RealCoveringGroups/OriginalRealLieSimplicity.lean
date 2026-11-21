import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity

/-!
# Real Lie simplicity from a compact real form

The compact-real-form hypothesis gives a faithful positive realization and hence
central radical of the actual real Lie algebra. Geometric almost-simplicity then
supplies the simplicity required by the original compact-extension theorem.

Home node: `unitary_shimura.real_lie_simplicity`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalRealLieSimplicityOver
    (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance originalRealLieSimplicityGrpObj
    (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalRealLieSimplicityTopology
    (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalRealLieSimplicitySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalRealLieSimplicityCharts
    (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalRealLieSimplicityLieGroup
    (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalRealLieSimplicityT2
    (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalRealLieSimplicityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalRealLieSimplicityAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalRealLieSimplicityFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A compact real form supplies the central-radical hypothesis, so geometric
almost-simplicity implies simplicity of the original real-point Lie algebra.
No Lie reductivity or simplicity is assumed.

Blueprint: unitary_shimura.real_lie_simplicity
-/
theorem isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    LieAlgebra.IsSimple ℝ Tangent := by
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  obtain ⟨dθ, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let := hrad
  exact isSimple_realLie_of_geometricallyAlmostSimple G hG

end Langlands.RealCoveringGroups
