import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.CompatibleTorusFromInitialCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.InitialSplitCartan

/-!
# The compatible split maximal torus for Proposition 5.2

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra originalCompactComponentsAlgClosure

set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed real geometric Borel of a split geometrically
almost-simple group contains a split geometrically maximal torus
stable under the original Cartan involution on real points. -/
theorem exists_original_compatible_splitMaximalTorus
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G) (hSplit : HasSplitMaximalTorus ℝ ℂ G)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ P : Subobject G, IsGeometricMaximalTorus ℝ ℂ G P ∧
      IsSplitTorus ℝ (P : Grp (Over S)) ∧ P ≤ B ∧
      ∀ x ∈ subgroupSchemePoints G P pt, θ x ∈ subgroupSchemePoints G P pt := by
  obtain ⟨T, hTsplit, hT⟩ := hSplit
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hTsplit.smooth
  let j := T.arrow.hom.hom.left
  let : j.IsOver S := ⟨Over.w T.arrow.hom.hom⟩
  let : IsMonHom (j.asOver S) := inferInstanceAs (IsMonHom T.arrow.hom.hom)
  let J : (pt ⟶ A.X) →* (pt ⟶ G.X) := realPointsMap j
  let hJ : ContMDiff (Chart A) (Chart G) ∞ J := contMDiff_realPointsMap A.X.left j
  let d := LieGroups.homLieHom J hJ
  have h := splitMaximalTorus_realDifferential_isSplitCartan G T hT hTsplit ϑ hϑ θ hθ hc
  let : d.range.IsCartanSubalgebra := h.1
  let : IsTriangularizable ℝ d.range (Tangent G) := h.2
  exact exists_stable_splitMaximalTorus_of_initial_splitCartan G hG B hB ϑ hϑ θ hθ hc
    T hT.1 hTsplit d.range rfl

end Langlands.RealCoveringGroups
