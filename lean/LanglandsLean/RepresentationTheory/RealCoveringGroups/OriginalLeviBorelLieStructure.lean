import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure

/-! # The original Borel–Levi intersection as an embedded Lie subgroup -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

attribute [local instance] algebraicCentralizerOver algebraicCentralizerGrpObj

local instance originalLeviBorelSmooth (Q : Grp (Over S)) [h : Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := h
local instance originalLeviBorelTopology (Q : Grp (Over S)) : TopologicalSpace (pt ⟶ Q.X) :=
  realPointsTopology Q.X.left
local instance originalLeviBorelCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance originalLeviBorelLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance originalLeviBorelTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

local instance originalLeviBorelT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left

private abbrev realHom {P Q : Grp (Over S)} (f : P ⟶ Q) :
    (pt ⟶ P.X) →* (pt ⟶ Q.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The Borel intersection with the centralizer of the original split-torus
exponential inherits an embedded Lie structure from the original group.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem exists_lieGroup_originalBorel_centralizer_intersection
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B : Subobject G) (hB : IsClosedSubgroupScheme G B)
    [IsAffine (B : Grp (Over S)).X.left] [Smooth (B : Grp (Over S)).X.hom]
    {T : Grp (Over S)} [IsAffine T.X.left] [Smooth T.X.hom]
    (j : T ⟶ (B : Grp (Over S))) (hT : IsSplitTorus ℝ T) (H : Tangent T)
    (hinc : ContMDiff (Chart T) (Chart (B : Grp (Over S))) ∞ (realHom j)) :
    let s := realHom (j ≫ B.arrow) (lieGroupExp (I := Chart T) H)
    let D := subgroupSchemePoints G B pt ⊓
      Subgroup.centralizer ({s} : Set (pt ⟶ G.X))
    ∃ (n : ℕ) (charts : ChartedSpace (Fin n → ℝ) D),
      let := charts
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ D ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) (Chart G) ∞ D.subtype ∧
        ∀ x : D, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) (Chart G) D.subtype x) := by
  intro s D
  let P := (B : Grp (Over S))
  let sB := realHom j (lieGroupExp (I := Chart T) H)
  let L := algebraicRealPointCentralizer P sB
  let Q : Grp (Over S) := L
  let : IsClosedImmersion L.arrow.hom.hom.left := isClosedSubgroupScheme_algebraicRealPointCentralizer P sB
  let : IsClosedImmersion B.arrow.hom.hom.left := hB
  let : IsAffine Q.X.left := isAffine_of_isAffineHom L.arrow.hom.hom.left
  have hsB : sB = lieGroupExp (I := Chart P)
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart P) (realHom j) H) :=
    lieGroupExp_naturality (realHom j) hinc H
  let : Smooth Q.X.hom := by
    change Smooth (algebraicRealPointCentralizer P sB : Grp (Over S)).X.hom
    rw [hsB]
    apply algebraicRealPointCentralizer_exp_smooth_of_splitTorus j hT
    exact LinearMap.mem_range_self _ H
  let f : Q ⟶ G := L.arrow ≫ B.arrow
  let i := f.hom.hom.left
  let : IsClosedImmersion i := by
    change IsClosedImmersion (L.arrow.hom.hom.left ≫ B.arrow.hom.hom.left)
    infer_instance
  let : i.IsOver S := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (i.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  let I := realHom B.arrow
  let J := realHom L.arrow
  let F := realHom f
  have hF (x : pt ⟶ Q.X) : F x = I (J x) := by
    change x ≫ (L.arrow ≫ B.arrow).hom.hom = (x ≫ L.arrow.hom.hom) ≫ B.arrow.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  have hs : s = I sB := by
    change lieGroupExp (I := Chart T) H ≫ (j ≫ B.arrow).hom.hom =
      (lieGroupExp (I := Chart T) H ≫ j.hom.hom) ≫ B.arrow.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  let : Mono B.arrow.hom.hom := (Grp.forget (Over S)).map_mono B.arrow
  have hI : Function.Injective I := fun _ _ h ↦ (cancel_mono B.arrow.hom.hom).mp h
  have hcL : J.range = Subgroup.centralizer ({sB} : Set (pt ⟶ P.X)) :=
    subgroupSchemePoints_algebraicRealPointCentralizer P sB
  have hRange : F.range = D := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : J y ∈ J.range := ⟨y, rfl⟩
      rw [hcL] at hy
      have hc : sB * J y = J y * sB :=
        Subgroup.mem_centralizer_iff.mp hy sB (Set.mem_singleton _)
      refine ⟨⟨J y, (hF y).symm⟩, ?_⟩
      change F y ∈ Subgroup.centralizer ({s} : Set (pt ⟶ G.X))
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz, hs, hF, ← map_mul, ← map_mul, hc]
    · rintro ⟨hxB, hxL⟩
      obtain ⟨y, hy⟩ : x ∈ I.range := hxB
      change I y = x at hy
      subst x
      change I y ∈ Subgroup.centralizer ({s} : Set (pt ⟶ G.X)) at hxL
      have hc : sB * y = y * sB := by
        apply hI
        rw [map_mul, map_mul, ← hs]
        exact Subgroup.mem_centralizer_iff.mp hxL s (Set.mem_singleton _)
      have hy' : y ∈ J.range := by
        rw [hcL, Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz, hc]
      obtain ⟨z, hz⟩ := hy'
      exact ⟨z, (hF z).trans (congrArg I hz)⟩
  obtain ⟨he, hFs, hFd⟩ : IsClosedEmbedding F ∧ ContMDiff (Chart Q) (Chart G) ∞ F ∧
      (∀ x : pt ⟶ Q.X, Function.Injective (mfderiv (Chart Q) (Chart G) F x)) :=
    realPointsMap_smoothClosedEmbedding Q.X.left i
  let Result (U : Subgroup (pt ⟶ G.X)) : Prop := ∃ (n : ℕ) (charts : ChartedSpace (Fin n → ℝ) U),
      let := charts
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ U ∧ ContMDiff 𝓘(ℝ, Fin n → ℝ) (Chart G) ∞ U.subtype ∧
        ∀ x : U, Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) (Chart G) U.subtype x)
  have h : Result F.range := by
    let charts := embeddedImageChartedSpace (V := Model Q) F he.toIsEmbedding
    exact ⟨realPointsDimension Q.X.left, charts, embeddedImage_lieGroup F he.toIsEmbedding,
      (embeddedImage_subtype_smoothEmbedding F he.toIsEmbedding hFs hFd).2⟩
  exact hRange ▸ h

end Langlands.RealCoveringGroups

