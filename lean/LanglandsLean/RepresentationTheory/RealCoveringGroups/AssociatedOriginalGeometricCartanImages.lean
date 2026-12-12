import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricCartanImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualAssociatedLatticeImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPositiveCartanImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanIdentification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanImageAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NestedCartanCoverCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRationalEndpointBundle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactImageFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity

/-! # Associated original Cartan images from geometric root data

Retained and dual branches derive endpoint data, lattice radicals, positive images,
and integral root-length reciprocals. Only the actual geometric setup and compatible
root-datum realizations remain inputs.
Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

abbrev associatedFullGeometryOver := fun Y ↦ @RealGroupPoints.over Y
abbrev associatedFullGeometryGrp := fun Y ↦ @RealGroupPoints.groupObject Y
abbrev associatedFullGeometryTopology := fun Y ↦ @RealGroupPoints.topology Y
abbrev associatedFullGeometrySmooth := fun Y ↦ @RealGroupPoints.smooth Y
abbrev associatedFullGeometryChartedSpace := fun Y ↦ @RealGroupPoints.charts Y
abbrev associatedFullGeometryLieGroup := fun Y ↦ @RealGroupPoints.lieGroup Y
abbrev associatedFullGeometryT2Space := fun Y ↦ @RealGroupPoints.hausdorff Y
attribute [local instance] associatedFullGeometryOver associatedFullGeometryGrp
  associatedFullGeometryTopology associatedFullGeometrySmooth associatedFullGeometryChartedSpace
  associatedFullGeometryLieGroup associatedFullGeometryT2Space
local instance associatedFullGeometryAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance associatedFullGeometryFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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


local instance associatedFullGeometryLatticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both Cartan images for supplied original and associated realized root data.
This is not a theorem from bare Definition 1.1: the compatible realizations remain
explicit inputs. Lattice and positive-image facts are derived internally. -/
theorem associated_original_geometric_cartan_images_retained
    [ConnectedSpace E]
    {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing I ℚ X Y) [Fintype I] [Q.IsRootSystem]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible]
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice Q (Q.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice Q) le_rfl) G P)
    (long : I)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    {G' : Grp (Over (Spec R))} {P' : Subobject G'}
    (hret : (∀ i, relativeRootLength Q long i = 1) ∨ Q.IsG2)
    (d' : SplitRealRootDatum (associatedRootDatum Q) G' P')
    (f' : T[P'] ⟶ T[P])
    (hf' : ∀ y, d'.cocharacter y ≫ f' = d.cocharacter ((associatedLatticeMap Q (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (Q.corootSpan ℤ)) y))
    (M' : Subgroup (S ⟶ (T[P']).X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
 :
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
  obtain ⟨t, ht⟩ := exists_integral_relativeRootLength_reciprocal Q long hmax
  exact original_cartan_images_of_geometric_root_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hC Q d long t ht hmax d' f'
    (associatedLatticeMap Q (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (Q.corootSpan ℤ)) hf'
    (mem_range_associatedLatticeMap_of_retained_iff Q long hmax t ht hret) M' hM'
    (associatedCartanMap_identityComponent_retained Q d d' f' hf')

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both Cartan images for supplied original and associated realized root data.
This is not a theorem from bare Definition 1.1: the compatible realizations remain
explicit inputs. Lattice and positive-image facts are derived internally. -/
theorem associated_original_geometric_cartan_images_dual
    [ConnectedSpace E]
    {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (Q : RootPairing I ℚ X Y) [Fintype I] [Q.IsRootSystem]
    [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible] [Q.IsNotG2]
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice Q (Q.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice Q) le_rfl) G P)
    (long : I)
    (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
    {G' : Grp (Over (Spec R))} {P' : Subobject G'}
    (d' : SplitRealRootDatum (associatedDualRootDatum Q long hmax) G' P')
    (f' : T[P'] ⟶ T[P])
    (hf' : ∀ y, d'.cocharacter y ≫ f' = d.cocharacter ((associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)) y))
    (M' : Subgroup (S ⟶ (T[P']).X)) (hM' : ∀ p, p ∈ M' ↔ p ^ 2 = 1)
 :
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
  obtain ⟨t, ht⟩ := exists_integral_relativeRootLength_reciprocal Q long hmax
  exact original_cartan_images_of_geometric_root_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hC Q d long t ht hmax d' f'
    (associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)) hf'
    (mem_range_associatedDualLatticeMap_iff Q long _ (cast_integralNormalizedCorootForm Q long t ht)) M' hM'
    (associatedCartanMap_identityComponent_dual Q long hmax d d' f' hf')

end Langlands.RealCoveringGroups

