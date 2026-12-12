import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactImageFromSignNaturality

/-! # The original compact Cartan from involution inversion

The square-one identification follows from the actual involution on the closed
split Cartan, without any original root-datum or lattice-coordinate assumption.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
abbrev compactInversionOver := fun G ↦ @RealGroupPoints.over G
abbrev compactInversionGroup := fun G ↦ @RealGroupPoints.groupObject G
abbrev compactInversionTopology := fun G ↦ @RealGroupPoints.topology G
attribute [local instance] compactInversionOver compactInversionGroup compactInversionTopology

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact Cartan equals the image of the square-one subgroup of
its actual algebraic torus. This is derived from Cartan involution inversion. -/
theorem originalCompactCartan_eq_map_squareOne_of_involution
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)]
    (N : Subgroup (S ⟶ (P : Grp (Over (Spec R))).X)) (hN : ∀ x, x ∈ N ↔ x ^ 2 = 1) :
    compactCartanIntersection θ B = N.map ((yonedaGrp.map P.arrow).app (op S)).hom := by
  apply subgroup_eq_map_squareOne_of_membership _ (subgroupSchemePoints_injective G P S)
    (compactCartanIntersection θ B) N _ hN
  intro x
  have hx := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hreal B hA).2 x
  rw [hA] at hx
  exact hx

end Langlands.RealCoveringGroups

