import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelContractionCriterion

/-!
# Original Borel contraction for a prescribed regular Cartan direction

The original regular-Cartan filtration is constructed at the prescribed
direction. Geometric Borel maximality identifies that same filtration
with the original Borel before its matrix contraction criterion is used.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional
  geometricBorelFiltrationAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The original geometric Borel has the original contraction criterion
for every prescribed regular direction with the original positive-root
Lie image. The original matrix filtration is derived in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem geometricBorel_contraction_criterion_of_positiveRootImage
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom]
    [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
    ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
      (LieGroups.homLieDifferential (I := Chart C) (J := Chart G)
        (show (pt ⟶ C.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map B.arrow).app (op pt)).hom)).toLinearMap.range ≤
        a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) →
    ∀ g : pt ⟶ G.X, g ∈ subgroupSchemePoints G B pt ↔
      IsCompact (closure (Set.range (fun t : ℝ≥0 ↦
        lieGroupExp (I := Chart G) (-((t : ℝ) • (H : Tangent G))) * g *
          lieGroupExp (I := Chart G) ((t : ℝ) • (H : Tangent G))))) := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha H hreg hBpos
  obtain ⟨n, R, w, m, c, P, s, p, hR, hm, hmat, hc, hP, hpoints,
      hs, hsp, hr, hsm, hconn, hsolv⟩ :=
    exists_regularCartan_filtration_splitTorus_projection T hT hSplit a ha H hreg
  let : IsClosedImmersion R.hom.hom.left := hR
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let U := equalizerSubobject (p ≫ s) (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel R m P hP hpoints (p ≫ s) hr).1
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : Smooth (U : Grp (Over S)).X.hom :=
    specializationKernel_smooth R m P hP hpoints (p ≫ s) hr
  have hPimage := filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    a H R m w hm hmat P hP hpoints T.arrow s p hsp hs ha hr U rfl
  have hBP : B ≤ P := by
    apply subgroupScheme_le_of_realDifferential_range_le B P hP
    rw [hPimage]
    exact hBpos
  have heq : B = P := eq_geometricBorel_of_le_of_isSolvable_complexPoints
    G B P hB hBclosed hP (hsolv ℂ) hBP
  have hpointsB : subgroupSchemePoints G B pt = cocharacterFiltrationAlgebraPoints R m ℝ := by
    rw [heq]
    exact hpoints ℝ
  exact geometricBorel_contraction_criterion_of_original_filtration
    B R m w (H : Tangent G) hm hmat hpointsB

end Langlands.RealCoveringGroups
