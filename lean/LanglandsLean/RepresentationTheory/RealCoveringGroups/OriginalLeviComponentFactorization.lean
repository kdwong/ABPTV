import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.AlgebraicGeometry.RealPointsClosedImmersion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionTransport
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # The Borel component factorization on the ambient real Levi subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure RealGroupPoints.topologicalGroup

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Borel component factorization holds on the image of the
algebraic exponential centralizer inside the original real point group.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_originalRealLevi_borel_mul_identityComponent
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (B : Subgroup (pt ⟶ G.X)) (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (H : a)
    (hneg : mulAutDifferential θ hθ hθi (H : Tangent G) = -(H : Tangent G)) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range = a.toSubmodule →
    let C := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
    let L := subgroupSchemePoints G C pt
    ∀ g : L, ∃ b : B.comap L.subtype, ∃ z : Subgroup.connectedComponentOfOne L,
      (b : L) * (z : L) = g := by
  intro A _ _ _ ha C L
  let J := (C : Grp (Over S))
  let : IsClosedImmersion C.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  let : IsAffine J.X.left := isAffine_of_isAffineHom C.arrow.hom.hom.left
  let : IsTopologicalGroup (pt ⟶ J.X) := realPoints_isTopologicalGroup (G := J.X.left)
  have hprod := exists_borel_mul_identityComponent_algebraicExpCentralizer
    G T hT hSplit ϑ hϑ θ hreal hc hθ hθi B hB a H hneg ha
  let j := realGroupHom C.arrow
  let f : (pt ⟶ J.X) →* L := j.rangeRestrict
  have hj : Continuous j := continuous_realPoints_postcomp C.arrow.hom.hom
  have hf : Continuous f := hj.subtype_mk _
  intro g
  obtain ⟨x, rfl⟩ := j.rangeRestrict_surjective g
  obtain ⟨b, z, hbz⟩ := hprod x
  have hz : f (z : pt ⟶ J.X) ∈ Subgroup.connectedComponentOfOne L := by
    change f (z : pt ⟶ J.X) ∈ connectedComponent (1 : L)
    simpa only [map_one] using hf.mapsTo_connectedComponent (1 : pt ⟶ J.X) z.property
  refine ⟨⟨f b, b.property⟩, ⟨f z, hz⟩, ?_⟩
  change f (b : pt ⟶ J.X) * f (z : pt ⟶ J.X) = f x
  rw [← map_mul, hbz]

set_option backward.isDefEq.respectTransparency false in
/-- The closed inclusion identifies the real points of the algebraic
subgroup with its image as a topological group.

Blueprint: unitary_shimura.imaginary_levi_components
-/
def originalRealSubgroup_realPointsEquiv
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M) :
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    (pt ⟶ J.X) ≃ₜ* subgroupSchemePoints G M pt := by
  intro J hMi hJa
  let := hMi
  let := hJa
  let i := realGroupHom M.arrow
  have hi : IsClosedEmbedding (i : (pt ⟶ J.X) → (pt ⟶ G.X)) :=
    isClosedEmbedding_realPoints_closedImmersion M.arrow.hom.hom
  have hiR : Set.range (i : (pt ⟶ J.X) → (pt ⟶ G.X)) =
      (subgroupSchemePoints G M pt : Set (pt ⟶ G.X)) := rfl
  let e := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hiR)
  exact { e with map_mul' := fun x y ↦ Subtype.ext (i.map_mul x y) }

set_option backward.isDefEq.respectTransparency false in
/-- Composing the canonical real-point equivalence with the subgroup
inclusion recovers the original algebraic inclusion on real points.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realPointsEquiv_apply
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (x : pt ⟶ (M : Grp (Over S)).X) :
    (originalRealSubgroup_realPointsEquiv G M hM x : pt ⟶ G.X) = realGroupHom M.arrow x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical real-point equivalence is smooth in both directions
for the finite-dimensional Lie group structure on the ambient subgroup.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realPointsEquiv_smooth
    (G : Grp (Over S)) [IsAffine G.X.left]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    (hS : Smooth (M : Grp (Over S)).X.hom)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let J := (M : Grp (Over S))
    let : IsClosedImmersion M.arrow.hom.hom.left := hM
    let : IsAffine J.X.left := isAffine_of_isAffineHom M.arrow.hom.hom.left
    let : Smooth J.X.hom := hS
    let L := subgroupSchemePoints G M pt
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L],
      let e := originalRealSubgroup_realPointsEquiv G M hM
      ContMDiff (Chart J) 𝓘(ℝ, E) ∞ e ∧ ContMDiff 𝓘(ℝ, E) (Chart J) ∞ e.symm := by
  intro J hMi hJa hJs L _ _ e
  let := hMi
  let := hJa
  let := hJs
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom e e.continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm e.symm.continuous⟩

set_option backward.isDefEq.respectTransparency false in
/-- The differential image of the real points of a closed subgroup scheme
is the differential image of the inclusion of its ambient point subgroup.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalRealSubgroup_realDifferential_range
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (M : Subobject G) (hM : IsClosedSubgroupScheme G M)
    [IsAffine (M : Grp (Over S)).X.left] [Smooth (M : Grp (Over S)).X.hom]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let L := subgroupSchemePoints G M pt
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L],
    (h : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype) →
    (LieGroups.homLieDifferential (I := Chart (M : Grp (Over S))) (J := Chart G)
      (realGroupHom M.arrow)).toLinearMap.range =
      (LieGroups.homLieHom L.subtype h).toLinearMap.range := by
  intro L _ _ h
  let e := originalRealSubgroup_realPointsEquiv G M hM
  obtain ⟨he, heInv⟩ := originalRealSubgroup_realPointsEquiv_smooth (E := E) G M hM
    (inferInstance : Smooth (M : Grp (Over S)).X.hom)
  have hcomp : L.subtype.comp e.toMonoidHom = realGroupHom M.arrow :=
    MonoidHom.ext (originalRealSubgroup_realPointsEquiv_apply G M hM)
  have hsurj := (LieGroups.equivLieEquiv e.toMulEquiv he heInv).surjective
  rw [← hcomp, LieGroups.homLieDifferential_comp _ _ he h]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)

end Langlands.RealCoveringGroups
