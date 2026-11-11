import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationSolvability

/-!
# Filtration and projection onto the original regular split torus

A regular original Cartan element gives an ordered cocharacter filtration
whose specialization splits through the original split torus. The same
filtration is smooth, geometrically connected, and solvable on points over
every real algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator
open CategoryTheory.CartesianMonoidalCategory

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- A regular original split Cartan element gives a smooth geometrically
connected cocharacter filtration, with specialization split by projection
to the original torus. Its points over every real algebra are solvable.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_regularCartan_filtration_splitTorus_projection
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    let A := (T : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
        ∃ (n : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ n)
          (w : Fin n → ℝ) (m : Fin n → ℤ) (c : 𝔾ₘ RR ⟶ A) (P : Subobject G)
          (s : A ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ A),
          IsClosedImmersion ρ.hom.hom.left ∧
          (∀ i k, m i < m k ↔ w i < w k) ∧
          (∀ t : ℝ, (generalLinearRealPointHom G.X.left n ρ
            (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (H : Tangent G))) :
              Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i))) ∧
          (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n ρ
            (cocharacterRealMap (c ≫ T.arrow) u) : Matrix (Fin n) (Fin n) ℝ) =
              Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
          IsClosedSubgroupScheme G P ∧
          (∀ (B : Type) [CommRing B] [Algebra ℝ B],
            subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints ρ m B) ∧
          s ≫ P.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
          (∀ (B : Type) [CommRing B] [Algebra ℝ B]
            (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
            (generalLinearPointHom G.X.left n B ρ
              (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
                if m i = m k then
                  (generalLinearPointHom G.X.left n B ρ (x ≫ P.arrow.hom.hom)) i k else 0) ∧
          Smooth (P : Grp (Over S)).X.hom ∧
          GeometricallyConnected (P : Grp (Over S)).X.hom ∧
          ∀ (B : Type) [CommRing B] [Algebra ℝ B],
            Group.IsSolvable (specOver ℝ B ⟶ (P : Grp (Over S)).X) := by
  dsimp only
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha H hreg
  have hH : (H : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range := by
    rw [ha]
    exact H.property
  have hcent := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots
    T hT hSplit a ha H hreg
  obtain ⟨n, ρ, w, m, c, hρ, hm, hmat, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp
      T.arrow hSplit (H : Tangent G) hH
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨P, hP, hPpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ m
  obtain ⟨Q, hQ, hQpts⟩ := exists_closedSubgroup_cocharacterFiltration ρ (-m)
  obtain ⟨r, _, hr⟩ :=
    exists_cocharacterFiltrationSchemeRetraction ρ m P hP hPpts (c ≫ T.arrow) hc
  let : GrpObj (multiplicativeGroup RR) := multiplicativeGroup.instGrpObj RR
  let : IsCommMonObj (multiplicativeGroup RR) :=
    (Langlands.Tori.isSplitTorus_splitTorus ℝ (FGModuleCat.of ℤ ℤ)).isCommMonObj
  let ci : 𝔾ₘ RR ⟶ 𝔾ₘ RR := Grp.ofHom ι[(multiplicativeGroup RR)]
  let c' := ci ≫ c ≫ T.arrow
  have hcinv (u : ℝˣ) : cocharacterRealMap c' u =
      cocharacterRealMap (c ≫ T.arrow) u⁻¹ := by
    rw [map_inv]
    simp only [cocharacterRealMap_apply, c', Grp.comp_hom_hom]
    change gmRealPoint u ≫ ι[(multiplicativeGroup RR)] ≫ (c ≫ T.arrow).hom.hom =
      (gmRealPoint u ≫ (c ≫ T.arrow).hom.hom)⁻¹
    have hi : gmRealPoint u ≫ ι[(multiplicativeGroup RR)] = (gmRealPoint u)⁻¹ :=
      (CategoryTheory.Hom.inv_def (gmRealPoint u)).symm
    calc
      _ = (gmRealPoint u ≫ ι[(multiplicativeGroup RR)]) ≫ (c ≫ T.arrow).hom.hom :=
        (Category.assoc _ _ _).symm
      _ = _ := (congrArg (fun v : pt ⟶ multiplicativeGroup RR ↦
        v ≫ (c ≫ T.arrow).hom.hom) hi).trans
          (GrpObj.inv_comp (gmRealPoint u) (c ≫ T.arrow).hom.hom)
  have hc' (u : ℝˣ) : (generalLinearRealPointHom G.X.left n ρ
      (cocharacterRealMap c' u) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ ((u ^ (-m) i : ℝˣ) : ℝ)) := by
    rw [hcinv, hc]
    simp only [Pi.neg_apply, inv_zpow, zpow_neg]
  obtain ⟨r', _, hr'⟩ := exists_cocharacterFiltrationSchemeRetraction ρ (-m) Q hQ hQpts c' hc'
  let z : ℝˣ := Units.mk0 2 (by norm_num)
  have hz : 1 < (z : ℝ) := by norm_num [z]
  let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) (H : Tangent G))
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r' (0 : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
  let N := (U : Grp (Over S))
  have hs := exists_cocharacterFiltrationCentralizerSplitting ρ m P hP hPpts
    (c ≫ T.arrow) z hz (hc z) r hr
  dsimp only at hs
  rw [hcentral z hz] at hs
  obtain ⟨s, p, hsi, hps, hsp, _⟩ := hs
  have hsm : Smooth K.X.hom :=
    cocharacterFiltration_smooth_of_exponentialCentralizerSplitting
      T.arrow hSplit (H : Tangent G) hH ρ m P hP hPpts r hr s p hps hsp
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ (-m) Q hQ hQpts r' hr').1
  let : IsAffine (Q : Grp (Over S)).X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine N.X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : LocallyOfFiniteType K.X.hom := by rw [← P.arrow.hom.hom.w]; infer_instance
  let : LocallyOfFiniteType N.X.hom := by
    rw [← (U.arrow ≫ Q.arrow).hom.hom.w, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hI := universallyInjective_oppositeSpecializationKernel_mul_filtration
    ρ m P Q hPpts hQ hQpts r' hr'
  have hconn : GeometricallyConnected K.X.hom := by
    apply geometricallyConnected_of_connected_algClosed_scalarExtension
    intro k _ _ _
    let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
    let F := Over.pullback b
    have hd := isDominant_scalarExtension_oppositeSpecializationProduct_of_diagonal k
      T.arrow hSplit a ha H ρ m w hm hmat P Q hP hQ hPpts hQpts r r' hr hr' s p hsi hps hsp
    let : IrreducibleSpace (F.obj K.X).left :=
      irreducibleSpace_scalarExtension_of_dominant_universallyInjective_subgroupProduct k
        (U.arrow ≫ Q.arrow) P.arrow
        (irreducibleSpace_scalarExtension_of_geometricallyConnected k G) hd hI
    change ConnectedSpace (F.obj K.X).left
    infer_instance
  have hsplit : ∃ (s : A ⟶ K) (p : K ⟶ A),
      s ≫ P.arrow = T.arrow ∧ p ≫ s = r ∧ s ≫ p = 𝟙 A := by
    have hex : ∃ (s : (L : Grp (Over S)) ⟶ K) (p : K ⟶ (L : Grp (Over S))),
        s ≫ P.arrow = L.arrow ∧ p ≫ s = r ∧ s ≫ p = 𝟙 (L : Grp (Over S)) :=
      ⟨s, p, hsi, hps, hsp⟩
    change L = T at hcent
    rw [hcent] at hex
    exact hex
  obtain ⟨sT, pT, hsT, hpsT, hspT⟩ := hsplit
  have hrT : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B ρ
        (x ≫ ((pT ≫ sT) ≫ P.arrow).hom.hom)) i k =
          if m i = m k then
            (generalLinearPointHom G.X.left n B ρ (x ≫ P.arrow.hom.hom)) i k else 0 := by
    rw [hpsT]
    exact hr
  refine ⟨n, ρ, w, m, c, P, sT, pT, hρ, hm, hmat, hc, hP, hPpts,
    hsT, hspT, hrT, hsm, hconn, ?_⟩
  intro B _ _
  exact isSolvable_cocharacterFiltration_points_of_splitTorus_specialization
    ρ m P hP hPpts hSplit pT sT hrT B

end Langlands.RealCoveringGroups
