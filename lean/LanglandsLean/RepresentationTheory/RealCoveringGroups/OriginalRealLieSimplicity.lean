import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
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

abbrev originalRealLieSimplicityOver := fun Y ↦ @RealGroupPoints.over Y
abbrev originalRealLieSimplicityGrpObj := fun Y ↦ @RealGroupPoints.groupObject Y
abbrev originalRealLieSimplicityTopology := fun Y ↦ @RealGroupPoints.topology Y
abbrev originalRealLieSimplicitySmooth := fun Y ↦ @RealGroupPoints.smooth Y
abbrev originalRealLieSimplicityCharts := fun Y ↦ @RealGroupPoints.charts Y
abbrev originalRealLieSimplicityLieGroup := fun Y ↦ @RealGroupPoints.lieGroup Y
abbrev originalRealLieSimplicityT2 := fun Y ↦ @RealGroupPoints.hausdorff Y
attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
local instance originalRealLieSimplicityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨ENat.LEInfty.minSmoothness_le_infty⟩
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
