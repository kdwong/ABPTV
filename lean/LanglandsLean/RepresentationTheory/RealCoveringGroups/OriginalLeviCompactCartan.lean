import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorSubgroupImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
import Mathlib.Logic.Equiv.Option
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus

/-! # The compact Cartan condition for Levi factor multiplication -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieGroups LieModule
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
set_option maxHeartbeats 1500000 in
/-- Compact Cartan containment, the compact Cartan centralizer
description, and the Borel component decomposition on the original
imaginary-parameter Levi, with the given original Levi charts.

Blueprint: unitary_shimura.imaginary_levi_components
-/
theorem originalLevi_ambient_compactCartan_and_components
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (B : Subgroup (pt ⟶ G.X)) (hB : borelThetaIntersection θ B = subgroupSchemePoints G T pt)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (ν : a →ₗ[ℝ] ℂ) (hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G)) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    (homLieDifferential (I := Chart A) (J := Chart G) (realGroupHom T.arrow)).toLinearMap.range =
      a.toSubmodule →
    let s := lieGroupExp (I := Chart G) (imaginaryParameterElement a ν : Tangent G)
    let L := subgroupSchemePoints G (algebraicRealPointCentralizer G s) pt
    let K := cartanFixedSubgroup θ
    ∀ [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L] [IsTopologicalGroup L] [T2Space L]
      (hL : ContMDiff 𝓘(ℝ, E) (Chart G) ∞ L.subtype),
    let d := homLieHom L.subtype hL
    Function.Injective d →
    d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule →
    B ⊓ K ≤ L ∧
    (∀ (x y : borelThetaIntersection θ B), Commute (x : pt ⟶ G.X) (y : pt ⟶ G.X)) ∧
    (B.comap L.subtype ⊓ K.comap L.subtype =
      Subgroup.centralizer
        (exponentialSubgroup (M := 𝓘(ℝ, E)) (a.comap d).toSubmodule : Set L) ⊓ K.comap L.subtype) ∧
    ∀ g : L, ∃ b : B.comap L.subtype, ∃ z : Subgroup.connectedComponentOfOne L,
      (b : L) * (z : L) = g := by
  intro A iT aT sT ha s L K _ _ _ _ hL d hdi hdr
  let := iT
  let := aT
  let := sT
  have hComm {x y : pt ⟶ G.X} (hx : x ∈ subgroupSchemePoints G T pt)
      (hy : y ∈ subgroupSchemePoints G T pt) : Commute x y := by
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact (show Commute x' y' from Langlands.Tori.realPoints_mul_comm A hSplit x' y').map
      (realGroupHom T.arrow)
  have hBK : (B ⊓ K) = subgroupSchemePoints G T pt ⊓ K := by
    rw [show K = cartanFixedSubgroup θ from rfl, ← compactCartanIntersection_eq θ B,
      compactCartanIntersection, hB]
  have hT_L : T ≤ algebraicRealPointCentralizer G s :=
    splitTorus_le_algebraicCentralizer_exp T hSplit _
      (ha.symm ▸ (imaginaryParameterElement a ν).property)
  have hM : B ⊓ K ≤ L := by
    rw [hBK]
    exact inf_le_left.trans (subgroupSchemePoints_mono G hT_L pt)
  have hA : a.toSubmodule ≤ d.toLinearMap.range :=
    hdr.symm ▸ (fun x hx ↦ (cartanInImaginaryCentralizer a ν ⟨x, hx⟩).property)
  have hmap : (a.comap d).toSubmodule.map d.toLinearMap = a.toSubmodule :=
    Submodule.map_comap_eq_of_le hA
  let : Finite L.subtype.ker := by
    rw [MonoidHom.ker_eq_bot _ L.subtype_injective]
    infer_instance
  have hcentralizer := centralizer_exponentialSubgroup_eq_comap_original_splitTorus
    T hT.1 hSplit L.subtype hL (a.comap d).toSubmodule a ha hmap
  refine ⟨hM, fun x y ↦ hComm (hB ▸ x.property) (hB ▸ y.property), ?_,
    exists_originalRealLevi_borel_mul_identityComponent G T hT hSplit ϑ hϑ θ hreal hc hθ hθi B hB
      a (imaginaryParameterElement a ν) (hneg _) ha⟩
  rw [hcentralizer]
  simpa only [Subgroup.comap_inf] using congrArg (fun M : Subgroup (pt ⟶ G.X) ↦ M.comap L.subtype) hBK

end Langlands.RealCoveringGroups
