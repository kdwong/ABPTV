import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # A faithful smooth matrix representation of an original real group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted

set_option backward.isDefEq.respectTransparency false in
/-- The original real points of a smooth affine group admit a faithful
matrix representation smooth for the original real-point atlas.

Blueprint: affine_group_schemes.real_points_linear_representation
-/
theorem exists_faithful_smooth_realMatrixRepresentation
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] :
    ∃ (n : ℕ) (ρ : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ),
      Function.Injective ρ ∧ ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ := by
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
      toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType G.X.hom) }
  let : LieGroup (Chart G) ∞ (pt ⟶ G.X) := realPoints_lieGroup G.X.left
  let : T2Space (pt ⟶ G.X) := realPoints_t2Space G.X.left
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  obtain ⟨n, ρ₀, hi, hc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  exact ⟨n, ρ, hi, TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hc⟩

end Langlands.RealCoveringGroups
