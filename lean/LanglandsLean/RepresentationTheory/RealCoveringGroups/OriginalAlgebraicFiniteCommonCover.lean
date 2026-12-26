import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexAlgebraicClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanFiniteCommonCover

/-!
# Finite common coverings from the original algebraic Cartan involutions

Compactness of the original compact real form supplies the faithful real
matrix realization. Geometric connectedness supplies separation of regular
functions. Positivity of the original derived Cartan form supplies the
centrality of the solvable radical. These are conclusions of the algebraic
hypotheses, rather than additional hypotheses on the common covering.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology LieAlgebra
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsSmooth
local instance originalAlgebraicCoverConnected (G : Grp (Over (Spec RR)))
    [h : GeometricallyConnected G.X.hom] :
    GeometricallyConnected (G.X.left ↘ Spec RR) := h
attribute [local instance] originalCompactComponentsTopology originalCompactComponentsCharted
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
attribute [local instance] originalCompactComponentsLieGroup
local instance originalAlgebraicCoverTopologicalGroup (G : Grp (Over (Spec RR)))
    [IsAffine G.X.left] [Smooth G.X.hom] : IsTopologicalGroup (pt ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Chart G) ∞
attribute [local instance] originalCompactComponentsT2 originalCompactComponentsAlgClosure

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Derive the faithful smooth inverse-transpose realization and the
centrality of the full solvable radical from the original algebraic
Cartan involution and its compact real form.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_algebraic_cartan_realization
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    HasCentralRadical ℝ (Tangent G) ∧ ContMDiff (Chart G) (Chart G) ∞ θ ∧
      ∃ (n : ℕ) (R : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ),
        ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R ∧
        Function.Injective R ∧
        ∀ x, (R (θ x) : Matrix (Fin n) (Fin n) ℝ) =
          (↑((R x)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨_, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    let i := ϑ.hom.hom.left
    let : i.IsOver (Spec RR) := ⟨Over.w ϑ.hom.hom⟩
    let : IsMonHom (i.asOver (Spec RR)) := by
      change IsMonHom ϑ.hom.hom
      infer_instance
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap i from funext hreal]
    exact contMDiff_realPointsMap G.X.left i
  obtain ⟨n, F, Q, _, hRc, hRi, hRθ⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc
      (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
        (isDomain_complexification_of_geometricallyConnected G.X.left))
  let A := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let R : (pt ⟶ G.X) →* Aˣ :=
    (MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F)
  have hR : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R hRc
  refine ⟨hrad, hs, n, R, hR, hRi, ?_⟩
  intro x
  rw [hreal]
  exact hRθ x

end Langlands.RealCoveringGroups
