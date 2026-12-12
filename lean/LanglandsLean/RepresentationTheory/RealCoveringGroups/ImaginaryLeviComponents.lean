import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth

/-! # The Borel subgroup meets every real component of the imaginary-parameter Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
private theorem subgroupSchemePoints_mk_ofLE {G : Grp (Over S)}
    {P L : Subobject G} (h : P ≤ L) :
    subgroupSchemePoints (L : Grp (Over S)) (Subobject.mk (Subobject.ofLE P L h)) pt =
      (subgroupSchemePoints G P pt).comap (realGroupHom L.arrow) := by
  let A : Grp (Over S) := L
  let P' := Subobject.mk (Subobject.ofLE P L h)
  let e := Subobject.underlyingIso (Subobject.ofLE P L h)
  have hfac : P'.arrow ≫ L.arrow = e.hom ≫ P.arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk (Subobject.ofLE P L h),
      Category.assoc, Subobject.ofLE_arrow]
  have hpt (z : pt ⟶ (P' : Grp (Over S)).X) :
      (z ≫ P'.arrow.hom.hom) ≫ L.arrow.hom.hom = (z ≫ e.hom.hom.hom) ≫ P.arrow.hom.hom := by
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : (P' : Grp (Over S)) ⟶ G ↦ z ≫ f.hom.hom) hfac
  ext x
  change x ∈ subgroupSchemePoints A P' pt ↔
    realGroupHom L.arrow x ∈ subgroupSchemePoints G P pt
  rw [mem_subgroupSchemePoints_iff A P', mem_subgroupSchemePoints_iff G P]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z ≫ e.hom.hom.hom, (hpt z).symm⟩
  · rintro ⟨z, hz⟩
    let y := z ≫ e.inv.hom.hom
    refine ⟨y, subgroupSchemePoints_injective G L pt ?_⟩
    change (y ≫ P'.arrow.hom.hom) ≫ L.arrow.hom.hom = x ≫ L.arrow.hom.hom
    rw [hpt]
    have hy : y ≫ e.hom.hom.hom = z := by
      dsimp only [y]
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    rw [hy]
    exact hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The pullback of the original Borel meets every real component of the
algebraic exponential centralizer of a split Cartan element. The result
uses the actual centralizer inclusion and the original Borel subgroup.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_borel_mul_identityComponent_algebraicExpCentralizer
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
    let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
    let C := (L : Grp (Over S))
    let : IsClosedImmersion L.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
    let : IsAffine C.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
    let : IsTopologicalGroup (pt ⟶ C.X) := realPoints_isTopologicalGroup (G := C.X.left)
    let B_L := B.comap (realGroupHom L.arrow)
    ∀ g : pt ⟶ C.X, ∃ b : B_L, ∃ z : Subgroup.connectedComponentOfOne (pt ⟶ C.X),
      (b : pt ⟶ C.X) * (z : pt ⟶ C.X) = g := by
  intro A _ _ _ ha L C _ _ _ B_L
  let s := lieGroupExp (I := Chart G) (H : Tangent G)
  have hH : (H : Tangent G) ∈ (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
      (realGroupHom T.arrow)).toLinearMap.range := by
    rw [ha]
    exact H.property
  have hs : s ≫ ϑ.hom.hom = s⁻¹ := by
    rw [← hreal]
    change θ.toMonoidHom (lieGroupExp (I := Chart G) (H : Tangent G)) = s⁻¹
    rw [lieGroupExp_naturality θ.toMonoidHom hθ]
    change lieGroupExp (I := Chart G) (mulAutDifferential θ hθ hθi (H : Tangent G)) = s⁻¹
    rw [hneg, lieGroupExp_neg]
  let : Smooth C.X.hom :=
    algebraicRealPointCentralizer_exp_smooth_of_splitTorus T.arrow hSplit (H : Tangent G) hH
  let : GeometricallyConnected C.X.hom :=
    algebraicCentralizer_exp_geometricallyConnected_of_splitCartan T.arrow hSplit a ha H
  have hTL : T ≤ L := splitTorus_le_algebraicCentralizer_exp T hSplit (H : Tangent G) hH
  let T_L := Subobject.mk (Subobject.ofLE T L hTL)
  have hSplitL : IsSplitTorus ℝ (T_L : Grp (Over S)) :=
    IsSplitTorus.of_iso ℝ (Subobject.underlyingIso (Subobject.ofLE T L hTL)) hSplit
  have hMaxL : IsGeometricMaximalTorus ℝ ℂ C T_L :=
    hT.restrict (isClosedSubgroupScheme_algebraicRealPointCentralizer G s) hTL
  obtain ⟨ϑL, hι, hϑL, θL, hrealL, hcL, _⟩ :=
    exists_compactRealForm_algebraicRealPointCentralizer G s ϑ hϑ hs hc
  let J := realGroupHom L.arrow
  have hJθ (x : pt ⟶ C.X) : J (θL x) = θ (J x) := by
    rw [hrealL x, hreal (J x)]
    change (x ≫ ϑL.hom.hom) ≫ L.arrow.hom.hom = (x ≫ L.arrow.hom.hom) ≫ ϑ.hom.hom
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : C ⟶ G ↦ x ≫ f.hom.hom) hι
  have hInv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hInvL : Function.Involutive θL := by
    intro x
    rw [hrealL, hrealL, Category.assoc, ← Grp.comp_hom_hom, hϑL, Grp.id_hom_hom, Category.comp_id]
  have hBL : borelThetaIntersection θL B_L = subgroupSchemePoints C T_L pt := by
    rw [subgroupSchemePoints_mk_ofLE hTL, ← hB]
    ext x
    rw [mem_borelThetaIntersection_iff θL B_L hInvL]
    change (J x ∈ B ∧ J (θL x) ∈ B) ↔ J x ∈ borelThetaIntersection θ B
    rw [mem_borelThetaIntersection_iff θ B hInv, hJθ]
  let : IsClosedImmersion T_L.arrow.hom.hom.left := hMaxL.1
  let : IsAffine (T_L : Grp (Over S)).X.left := isAffine_of_isAffineHom T_L.arrow.hom.hom.left
  let : Smooth (T_L : Grp (Over S)).X.hom := hSplitL.smooth
  obtain ⟨nK, cK, hLK, hcomp, hθL, hθiL, _, b, hb, htri, e, he, hnegL, hab, φ, rot, f,
    χ, _, hφ, hrot, hf, hdf, hχ, hχall, hdχ, _⟩ :=
    exists_original_splitLinear_root_data C T_L θL hMaxL hSplitL ϑL hϑL hrealL hcL B_L hBL
  let := cK
  let := hLK
  let := hcomp
  let := hb
  let := htri
  let : Smooth (C.X.left ↘ S) := inferInstanceAs (Smooth C.X.hom)
  let : GeometricallyConnected (C.X.left ↘ S) := inferInstanceAs (GeometricallyConnected C.X.hom)
  obtain ⟨_, _, _, _, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm C ϑL hϑL θL hrealL hcL
  let : HasCentralRadical ℝ (Tangent C) := hRad
  obtain ⟨hmeet, _⟩ := exists_original_compactCartan_mem_connectedComponent
    C T_L θL hMaxL hSplitL ϑL hϑL hrealL hcL hθL hθiL
    b e he hnegL hab φ rot hφ hrot f hf hdf χ hχ hχall hdχ
  have hMB : cartanFixedSubgroup θL ⊓ subgroupSchemePoints C T_L pt ≤ B_L := by
    rw [← hBL, borelThetaIntersection]
    exact inf_le_right.trans inf_le_left
  exact exists_mul_identityComponent_of_meets_components B_L _ hMB hmeet

/-- The Borel product with the identity component lifts to the inverse
image of the Borel under a covering homomorphism.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem exists_borelPreimage_mul_identityComponent_of_coveringMap
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyPathConnectedSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) (B : Subgroup G)
    (hB : ∀ g : G, ∃ b : B, ∃ z : Subgroup.connectedComponentOfOne G, (b : G) * (z : G) = g) :
    ∀ x : E, ∃ b : B.comap p, ∃ z : Subgroup.connectedComponentOfOne E,
      (b : E) * (z : E) = x := by
  have hmeet (g : G) : ∃ b : B, (b : G) ∈ connectedComponent g := by
    obtain ⟨b, z, hz⟩ := hB g
    have hb : Continuous (fun y : G ↦ (b : G) * y) := continuous_const.mul continuous_id
    have hg : g ∈ connectedComponent (b : G) := by
      simpa only [mul_one, hz] using hb.mapsTo_connectedComponent (1 : G) z.property
    refine ⟨b, ?_⟩
    rw [← connectedComponent_eq hg]
    exact mem_connectedComponent
  intro x
  obtain ⟨u, hu, b, h⟩ :=
    exists_identityComponent_mul_preimage_of_coveringMap p hp B hmeet x⁻¹
  refine ⟨b⁻¹, (⟨u, hu⟩ : Subgroup.connectedComponentOfOne E)⁻¹, ?_⟩
  simpa only [Subgroup.coe_inv, mul_inv_rev, inv_inv] using (congrArg Inv.inv h).symm

end Langlands.RealCoveringGroups
