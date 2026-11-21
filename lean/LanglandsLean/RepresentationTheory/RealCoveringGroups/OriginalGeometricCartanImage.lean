import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanIdentification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanImageAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NestedCartanCoverCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRationalEndpointBundle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity

/-! # Both original Cartan images from geometric root data
This combines the original geometric compact image with positive-factor surjectivity.
The original and associated root datum realizations remain explicit setup inputs. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalFullGeometryOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalFullGeometryGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalFullGeometryTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalFullGeometryTopologicalGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : IsTopologicalGroup (S ⟶ Y.X) :=
  realPoints_isTopologicalGroup (G := Y.X.left)
local instance originalFullGeometrySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalFullGeometryChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalFullGeometryLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalFullGeometryT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalFullGeometrySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalFullGeometryAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalFullGeometryFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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
set_option backward.isDefEq.respectTransparency false in
/-- The original geometric compact image extends to the full original Cartan
using the actual positive-factor image and canonical covering-subgroup transport. -/
theorem original_cartan_images_of_geometric_root_data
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
    (M' : Subgroup (S ⟶ (T[P']).X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
    (hpositive :
      let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : IsAffineHom G'.X.hom := d'.algebraic.2.1
      let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
      let : IsClosedImmersion P'.arrow.hom.hom.left := d'.maximal.1
      let : IsAffine (T[P']).X.left := isAffine_of_isAffineHom P'.arrow.hom.hom.left
      (Subgroup.connectedComponentOfOne (S ⟶ (T[P']).X)).map
      ((yonedaGrp.map f').app (op S)).hom =
      Subgroup.connectedComponentOfOne (S ⟶ (T[P]).X)) :
    (M'.map (((yonedaGrp.map P.arrow).app (op S)).hom.comp
      ((yonedaGrp.map f').app (op S)).hom) =
      (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
    ((((yonedaGrp.map P.arrow).app (op S)).hom.comp
      ((yonedaGrp.map f').app (op S)).hom).range =
      (Subgroup.center (C.preimage (subgroupSchemePoints G P S))).map
        (C.proj.comp (C.preimage (subgroupSchemePoints G P S)).subtype)) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsAffineHom G'.X.hom := d'.algebraic.2.1
  let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
  let : IsClosedImmersion P'.arrow.hom.hom.left := d'.maximal.1
  let : IsAffine (T[P']).X.left := isAffine_of_isAffineHom P'.arrow.hom.hom.left
  let : Smooth (T[P']).X.hom := d'.split.smooth
  let : Smooth ((T[P']).X.left ↘ Spec R) := d'.split.smooth
  let : IsAddTorsionFree Y := IsAddTorsionFree.of_module_rat Y
  let : Module.Free ℤ (Q.corootSpan ℤ) := Module.free_of_finite_type_torsion_free'
  obtain ⟨q, hqval, hq, hcompact⟩ := original_compact_image_of_geometric_root_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hC Q d long t ht hmax d' f' ψ hf' hψ M' hM'
  refine ⟨hcompact, ?_⟩
  let N := d.cocharacterSignHom.range
  have hN (p) : p ∈ N ↔ p ^ 2 = 1 := d.mem_range_cocharacterSignHom_iff p
  have hMN := originalCompactCartan_eq_map_squareOne_of_signMap d N hN M q hq hqval
  rw [hMN] at hcompact
  have hcompactT := compact_center_image_of_ambient_equality C
    ((yonedaGrp.map P.arrow).app (op S)).hom (subgroupSchemePoints_injective G P S)
    N M' ((yonedaGrp.map f').app (op S)).hom hcompact
  exact original_splitCartan_image_eq_center_image hT d'.split f' C N M' hN hM'
    hcompactT hpositive

end Langlands.RealCoveringGroups




