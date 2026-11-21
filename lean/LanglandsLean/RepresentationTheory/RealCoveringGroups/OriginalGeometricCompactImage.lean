import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRationalEndpointBundle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity

/-! # The metaplectic-root criterion for the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalCompactGeometryOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalCompactGeometryGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalCompactGeometryTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalCompactGeometrySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalCompactGeometryChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalCompactGeometryLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalCompactGeometryT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalCompactGeometrySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalCompactGeometryAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalCompactGeometryFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E W : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W E] [LieGroup 𝓘(ℝ, W) ∞ E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W)) C)

local notation "A" => borelThetaIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Kt" => C.preimage K
local notation "M" => compactCartanIntersection θ B


include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 7000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra in
/-- The original geometric group and its connected double cover imply the
actual compact centre-image equality. All endpoint generation, projections,
commutators, and metaplectic parity are constructed from the original data. -/
theorem original_compact_image_of_geometric_root_data
    [ConnectedSpace E]
    {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing I ℚ X Y) [Fintype I] [Q.IsRootSystem]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice Q (Q.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice Q) le_rfl) G P)
    (long : I) (t : I → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    {J X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    [Module.Free ℤ Y'] [Module.Finite ℤ Y']
    {D' : RootDatum J X' Y'} {G' : Grp (Over (Spec R))} {P' : Subobject G'}
    (d' : SplitRealRootDatum D' G' P')
    (f' : T[P'] ⟶ T[P]) (ψ : Y' →ₗ[ℤ] Q.corootSpan ℤ)
    (hf' : ∀ y, d'.cocharacter y ≫ f' = d.cocharacter (ψ y))
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm Q long t ht x y)
    (M' : Subgroup (S ⟶ (T[P']).X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1) :
    ∃ qM : Multiplicative (Q.corootSpan ℤ) →* M,
      (∀ x, (qM x : S ⟶ G.X) =
        ((yonedaGrp.map P.arrow).app (op S)).hom (d.cocharacterSignHom x)) ∧
      Function.Surjective qM ∧
    M'.map (((yonedaGrp.map P.arrow).app (op S)).hom.comp
      ((yonedaGrp.map f').app (op S)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad,
    φ, rot, χ, c, f, F, hR, hχ, hχall, hcoroot, hdc, hf, hdf, hF, hd, hi, hneg, hrest⟩ :=
    exists_original_metaplectic_root_criterion G P hP hT ϑ hϑ θ hθ B hA hc C hC d.almostSimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G d.almostSimple
  obtain ⟨hnotG2, hG2, eA, heA, hχd, hcd, hgen⟩ := hrest
  let Jtorus : (S ⟶ (T[P]).X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (op S)).hom
  have hAcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : A = Jtorus.range := hA
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ Jtorus.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ Jtorus.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T[P] hT p q).map Jtorus
  obtain ⟨r, hrc, hproj, hmeta, hcomm⟩ := exists_original_rational_endpoint_bundle G P
    hR hC.isTopologicalDoubleCover hi hneg hAcomm eA χ c (fun α ↦ (hχ α).2)
    hχd hcd hdc f hf hdf F hd hF Q d ϑ hϑ hθ hA hc
    (fun α ↦ (hχ α).1) hχall hcoroot long t ht hmax hnotG2 hG2
  obtain ⟨qM, hqval, hqsurj⟩ := exists_surjective_originalCompactSignMap_of_endpoints
    Q d C M (prescribedRootElements hR) hgen r hproj
  refine ⟨qM, hqval, hqsurj, ?_⟩
  exact original_compact_image_of_root_endpoints Q long t ht d d' f' ψ hf' hψ C M
    (prescribedRootElements hR) hgen r hproj
    (fun i ↦ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
      sl2DoubleCover (F (r i))) hmeta hcomm M' hM'

end Langlands.RealCoveringGroups


