import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusLogarithm
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Cartan projections on the original inducing subgroup

An algebraic projection to the original split torus extends its finite Cartan
projection and split logarithm. The maps are defined on the original subgroup
of real ambient points. Specialization component preservation proves the
component condition needed for the pseudospherical inducing character.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1800000

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "V" T:arg => (Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Chart" T:arg => 𝓘(ℝ, V T)

local instance parabolicFactorsOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance parabolicFactorsGrpObj (T : Grp (Over S)) :
    GrpObj (T.X.left.asOver S) := T.grp
local instance parabolicFactorsTopology (T : Grp (Over S)) :
    TopologicalSpace (pt ⟶ T.X) := realPointsTopology T.X.left
local instance parabolicFactorsTopologicalGroup (T : Grp (Over S)) [IsAffine T.X.left] :
    IsTopologicalGroup (pt ⟶ T.X) := realPoints_isTopologicalGroup (G := T.X.left)
local instance parabolicFactorsT2 (T : Grp (Over S)) [IsAffine T.X.left] :
    T2Space (pt ⟶ T.X) := realPoints_t2Space T.X.left
local instance parabolicFactorsSmooth (T : Grp (Over S)) [h : Smooth T.X.hom] :
    Smooth (T.X.left ↘ S) := h
local instance parabolicFactorsCharts (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth T.X.hom] : ChartedSpace (V T) (pt ⟶ T.X) := realPointsChartedSpace T.X.left
local instance parabolicFactorsLieGroup (T : Grp (Over S)) [IsAffine T.X.left]
    [Smooth T.X.hom] : LieGroup (Chart T) ∞ (pt ⟶ T.X) := realPoints_lieGroup T.X.left

set_option backward.isDefEq.respectTransparency false in
/-- The original inducing subgroup inherits continuous finite Cartan and
smooth split logarithm homomorphisms from its algebraic projection to the
original split torus. The finite factor preserves the ambient identity
component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_filtration_inducing_factors
    (G : Grp (Over S)) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (P Q : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over S))) (hQ : IsClosedSubgroupScheme G Q)
    [Smooth (Q : Grp (Over S)).X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    [CompactSpace (cartanFixedSubgroup θ)]
    (hA : borelThetaIntersection θ (subgroupSchemePoints G Q pt) = subgroupSchemePoints G P pt)
    {d : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ d)
    [IsClosedImmersion f.hom.hom.left] (weights : Fin d → ℤ)
    (hpoints : ∀ (D : Type) [CommRing D] [Algebra ℝ D],
      subgroupSchemePoints G Q (specOver ℝ D) = cocharacterFiltrationAlgebraPoints f weights D)
    (c : Langlands.AlgebraicGeometry.𝔾ₘ R ⟶ G)
    (hc : ∀ u : ℝˣ,
      (generalLinearRealPointHom G.X.left d f (cocharacterRealMap c u) :
        Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ weights i : ℝˣ) : ℝ)))
    (s : (P : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (p : (Q : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hsp : s ≫ p = 𝟙 (P : Grp (Over S))) (hs : s ≫ Q.arrow = P.arrow)
    (hr : ∀ (D : Type) [CommRing D] [Algebra ℝ D]
      (x : specOver ℝ D ⟶ (Q : Grp (Over S)).X) (i k : Fin d),
      (generalLinearPointHom G.X.left d D f (x ≫ ((p ≫ s) ≫ Q.arrow).hom.hom)) i k =
        if weights i = weights k then
          (generalLinearPointHom G.X.left d D f (x ≫ Q.arrow.hom.hom)) i k else 0)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IB : ModelWithCorners ℝ E H)
    [ChartedSpace H (subgroupSchemePoints G Q pt)]
    [LieGroup IB ∞ (subgroupSchemePoints G Q pt)] :
    let B := subgroupSchemePoints G Q pt
    let M := compactCartanIntersection θ B
    let T : Grp (Over S) := P
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let i : (pt ⟶ (Q : Grp (Over S)).X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map Q.arrow).app (Opposite.op pt)).hom
    let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
    let pR : (pt ⟶ (Q : Grp (Over S)).X) →* (pt ⟶ T.X) :=
      ((yonedaGrp.map p).app (Opposite.op pt)).hom
    let tangentCoordinates := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
    ∃ m : B →* M, ∃ logA : B →* Multiplicative (V T),
      Continuous m ∧ ContMDiff IB 𝓘(ℝ, V T) ∞ (fun b ↦ (logA b).toAdd) ∧
      (∀ x : pt ⟶ (Q : Grp (Over S)).X,
        (m (i.rangeRestrict x) : pt ⟶ G.X) *
          j (lieGroupExp (I := Chart T)
            (tangentCoordinates.symm (logA (i.rangeRestrict x)).toAdd)) = j (pR x)) ∧
      ∀ b : B, (b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
        (m b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) := by
  dsimp only
  let T : Grp (Over S) := P
  let U : Grp (Over S) := Q
  let B := subgroupSchemePoints G Q pt
  let M := compactCartanIntersection θ B
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion Q.arrow.hom.hom.left := hQ
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsAffine U.X.left := isAffine_of_isAffineHom Q.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  let i : (pt ⟶ U.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map Q.arrow).app (Opposite.op pt)).hom
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (Opposite.op pt)).hom
  let pR : (pt ⟶ U.X) →* (pt ⟶ T.X) :=
    ((yonedaGrp.map p).app (Opposite.op pt)).hom
  have hi : IsClosedEmbedding i := isClosedEmbedding_realPoints_closedImmersion Q.arrow.hom.hom
  let e : B ≃* (pt ⟶ U.X) := (MonoidHom.ofInjective hi.injective).symm
  have hec : Continuous e := by
    let h : (pt ⟶ U.X) ≃ₜ B :=
      (MonoidHom.ofInjective hi.injective).toEquiv.toHomeomorphOfIsInducing
        (hi.toIsEmbedding.codRestrict (i.range : Set (pt ⟶ G.X))
          (fun x ↦ ⟨x, rfl⟩)).isInducing
    exact h.symm.continuous
  have hes : ContMDiff IB (Chart U) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom hec
  have hps : ContMDiff (Chart U) (Chart T) ∞ pR := by
    let k := p.hom.hom.left
    let : k.IsOver S := ⟨Over.w p.hom.hom⟩
    let : IsMonHom (k.asOver S) := by
      change IsMonHom p.hom.hom
      infer_instance
    exact contMDiff_realPointsMap U.X.left k
  obtain ⟨mT, logT, hmTc, hlogTs, hfactorT, hmTcomp⟩ :=
    exists_original_splitCartan_logarithm G P hP hT ϑ hϑ θ hreal B hA
  let tangentCoordinates := LieGroups.lieAlgebraModelEquiv (I := Chart T) (G := pt ⟶ T.X)
  let coordinateHom := tangentCoordinates.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  let projection := pR.comp e.toMonoidHom
  let m := mT.comp projection
  let logA := (coordinateHom.comp logT).comp projection
  have hmc : Continuous m := hmTc.comp (hps.continuous.comp hec)
  have hlogs : ContMDiff IB 𝓘(ℝ, V T) ∞ (fun b ↦ (logA b).toAdd) :=
    hlogTs.comp (hps.comp hes)
  refine ⟨m, logA, hmc, hlogs, ?_, ?_⟩
  · intro x
    have hex : e (i.rangeRestrict x) = x :=
      (MonoidHom.ofInjective hi.injective).symm_apply_apply x
    change (mT (pR (e (i.rangeRestrict x))) : pt ⟶ G.X) *
      j (lieGroupExp (I := Chart T)
        (tangentCoordinates.symm
          (tangentCoordinates ((logT (pR (e (i.rangeRestrict x)))).toAdd)))) =
          j (pR x)
    rw [hex, tangentCoordinates.symm_apply_apply]
    exact hfactorT (pR x)
  · intro b hb
    apply hmTcomp
    have hrr : (p ≫ s) ≫ (p ≫ s) = p ≫ s := by
      rw [Category.assoc, ← Category.assoc s p s, hsp, Category.id_comp]
    have hcomp := cocharacterFiltration_specialization_mem_identityComponent_iff
      f weights Q hQ hpoints c hc (p ≫ s) hrr hr (e b)
    have heb : e b ≫ Q.arrow.hom.hom = (b : pt ⟶ G.X) :=
      MonoidHom.apply_ofInjective_symm hi.injective b
    have hproj : j (pR (e b)) = e b ≫ ((p ≫ s) ≫ Q.arrow).hom.hom := by
      rw [Category.assoc p s Q.arrow, hs]
      change (e b ≫ p.hom.hom) ≫ P.arrow.hom.hom = e b ≫ (p ≫ P.arrow).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    change j (pR (e b)) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)
    rw [hproj]
    apply hcomp.mp
    rwa [heb]

end Langlands.RealCoveringGroups
