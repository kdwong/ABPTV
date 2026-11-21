import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalData

/-! # The component quotient of the original geometric Borel -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
  originalAlgebraicCoverTopologicalGroup

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original geometric Borel has a Lie structure in its real-point
topology and has finitely many connected components. Its compact Cartan
retraction and connected kernel give the component quotient bound.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_lieGroup_and_finite_components
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt) :
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) Q),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ Q ∧ CompactSpace K ∧
        Finite (Q ⧸ Subgroup.connectedComponentOfOne Q) := by
  intro Q K
  obtain ⟨_, _, _, hcompact, nB, cB, hLB, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      m, _, _, _, _, _, _, _,
      _, hsim, _, hfinite, _⟩ :=
    exists_original_geometric_spherical_data G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA
  let : Finite (compactCartanIntersection θ Q) := hfinite
  let : SimplyConnectedSpace m.ker := hsim
  exact ⟨nB, cB, hLB, hcompact, finite_components_of_finite_character_connected_kernel m⟩

end Langlands.RealCoveringGroups
