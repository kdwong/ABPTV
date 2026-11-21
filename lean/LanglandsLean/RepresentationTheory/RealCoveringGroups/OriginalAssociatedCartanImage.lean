import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualTorusMapUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualGeometricCartanImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualAssociatedLatticeImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCartanSourceTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusCompactCoordinates
import Mathlib.Tactic.DefEqTransformations

/-! # The image of the associated Cartan homomorphism

For the connected double cover of the original split group, the map prescribed by
Definition 6.1 has image equal to the projection of the centre of the covering
Cartan. Its restriction to the associated compact Cartan has image equal to the
projection of the centre of the covering compact Cartan.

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
local instance originalAssociatedImageCocharacterCommGroup (U : Grp (Over (Spec R)))
    [IsCommMonObj U.X] : CommGroup (CocharacterGroup R U) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ U))

local instance originalAssociatedImageOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalAssociatedImageGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalAssociatedImageTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalAssociatedImageSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalAssociatedImageChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalAssociatedImageLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalAssociatedImageT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalAssociatedImageSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalAssociatedImageAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalAssociatedImageFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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
local notation "M" => compactCartanIntersection θ B

local instance originalAssociatedImageLatticeFree {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [Module.Finite ℤ L] : Module.Free ℤ L := by
  let : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  exact Module.free_of_finite_type_torsion_free'

private theorem originalAssociatedImage_simple [IsKilling ℝ 𝔤]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G) : IsSimple ℝ 𝔤 := by
  let : HasCentralRadical ℝ 𝔤 :=
    hasCentralRadical_of_radical_le ℝ 𝔤 (by rw [radical_eq_bot]; exact bot_le)
  exact isSimple_realLie_of_geometricallyAlmostSimple G hG

omit [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected (G.X.left ↘ Spec R)] in
include hT in
set_option backward.isDefEq.respectTransparency false in
private theorem prescribed_cartan_map_on_embedded_subgroups
    {J X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum J X Y}
    {G' : Grp (Over (Spec R))} {P' : Subobject G'} (d : SplitRealRootDatum D G' P')
    (ϑ' : G' ⟶ G') (hϑ' : ϑ' ≫ ϑ' = 𝟙 G')
    (θ' : MulAut (S ⟶ G'.X)) (hθ' : ∀ x, θ' x = x ≫ ϑ'.hom.hom)
    (B' : Subgroup (S ⟶ G'.X)) (hA' : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' S)
    [CompactSpace (cartanFixedSubgroup θ')] [IsCommMonObj (T[P]).X]
    (k : Y →ₗ[ℤ] Additive (CocharacterGroup R T[P])) (f : T[P'] ⟶ T[P])
    (hf : ∀ y, d.cocharacter y ≫ f = (k y).toMul)
    (N : Subgroup (S ⟶ (T[P']).X)) (hN : ∀ x, x ∈ N ↔ x ^ 2 = 1)
    (ZA ZM : Subgroup (S ⟶ G.X)) :
    let i : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    let j : (S ⟶ (T[P']).X) →* (S ⟶ G'.X) := ((yonedaGrp.map P'.arrow).app (op S)).hom
    (i.comp ((yonedaGrp.map f).app (op S)).hom).range = ZA →
    N.map (i.comp ((yonedaGrp.map f).app (op S)).hom) = ZM →
    ∃! g : T[P'] ⟶ T[P], (∀ y, d.cocharacter y ≫ g = (k y).toMul) ∧
      let Ψ := actualCartanSourceMap j (subgroupSchemePoints_injective G' P' S)
        (i.rangeRestrict.comp ((yonedaGrp.map g).app (op S)).hom)
      Ψ.range = ZA.subgroupOf i.range ∧
        ((compactCartanIntersection θ' B').subgroupOf j.range).map Ψ =
          ZM.subgroupOf i.range := by
  dsimp only
  intro hfull hcompact
  refine ⟨f, ⟨hf, ?_⟩, fun g hg ↦
    d.torusHom_eq_of_prescribed_actualCocharacters hT k g f hg.1 hf⟩
  let : IsAffineHom G'.X.hom := d.algebraic.2.1
  let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
  rw [originalCompactCartan_eq_map_squareOne_of_involution G' P' d.maximal.1
    d.split ϑ' hϑ' θ' hθ' B' hA' N hN]
  exact actualCartanSourceMap_images _ (subgroupSchemePoints_injective G' P' S)
    _ _ N ZA ZM hfull hcompact

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra in
/-- For the original connected double cover, the map prescribed on
cocharacters by Definition 6.1 has both centre images of Lemma 6.3. The
associated root datum is retained in simply laced type and in type `G₂`,
and dualized in the other types. The cocharacter map into the original
torus is characterized by its differential on the original coroot lattice.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem exists_original_associated_cartan_images
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    let : IsCommMonObj (T[P]).X := hT.isCommMonObj
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      let : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let : IsScalarTower ℚ ℝ (Module.Dual ℝ a) :=
        IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)),
        let : Nonempty a.root := ⟨long⟩
        let := originalAssociatedImage_simple G hG
        let : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
        ∀ (G' : Grp (Over (Spec R))) (P' : Subobject G')
          (ϑ' : G' ⟶ G') (_hϑ' : ϑ' ≫ ϑ' = 𝟙 G')
          (θ' : MulAut (S ⟶ G'.X)) (_hθ' : ∀ x, θ' x = x ≫ ϑ'.hom.hom)
          (B' : Subgroup (S ⟶ G'.X))
          (_hA' : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' S)
          (_hK' : CompactSpace (cartanFixedSubgroup θ')),
          let i : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
          let j : (S ⟶ (T[P']).X) →* (S ⟶ G'.X) := ((yonedaGrp.map P'.arrow).app (op S)).hom
          let ZA := (Subgroup.center (C.preimage A)).map (C.proj.comp (C.preimage A).subtype)
          let ZM := (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)
          let compare := fun {J X Y : Type} [AddCommGroup X] [AddCommGroup Y]
              {D : RootDatum J X Y} (d : SplitRealRootDatum D G' P')
              (ψ : Y →ₗ[ℤ] Q.corootSpan ℤ) ↦
            ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
              (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P])),
              (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential (I := Chart T[P])
                (J := Chart G) i v) ∧
              (∀ x, LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G)
                i (cocharacterIntegralDifferential T[P] (κ x)) = (x.val.val : 𝔤)) ∧
              ∃! f : T[P'] ⟶ T[P], (∀ y, d.cocharacter y ≫ f = (κ (ψ y)).toMul) ∧
                let Ψ := actualCartanSourceMap j (subgroupSchemePoints_injective G' P' S)
                  (i.rangeRestrict.comp ((yonedaGrp.map f).app (op S)).hom)
                Ψ.range = ZA.subgroupOf i.range ∧
                  ((compactCartanIntersection θ' B').subgroupOf j.range).map Ψ =
                    ZM.subgroupOf i.range
          (((∀ k, relativeRootLength Q long k = 1) ∨ Q.IsG2) →
            ∀ d : SplitRealRootDatum (associatedRootDatum Q) G' P',
              compare d (associatedLatticeMap Q
                (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ))) ∧
          (∀ h : ¬((∀ k, relativeRootLength Q long k = 1) ∨ Q.IsG2),
            let : Q.IsNotG2 := Q.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ h (Or.inr hG₂))
            ∀ d : SplitRealRootDatum (associatedDualRootDatum Q long hmax) G' P',
              compare d (associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap
                (Q.corootSpan ℤ))) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsCommMonObj (T[P]).X := hT.isCommMonObj
  have hgeometry := exists_actual_cartan_images_from_geometric_data (E := E) (W := W)
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  whnf at hgeometry
  refine hgeometry.elim fun a h ↦ h.elim fun ha h ↦
    h.elim fun htri h ↦ h.elim fun hkill hcore ↦ ?_
  refine ⟨a, ha, htri, hkill, ?_⟩
  whnf
  let := ha
  let := htri
  let := hkill
  let := originalAssociatedImage_simple G hG
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsScalarTower ℚ ℝ (Module.Dual ℝ a) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let Q := (IsKilling.rootSystem a).restrictScalarsRat
  intro long hmax
  whnf
  intro G' P' ϑ' hϑ' θ' hθ' B' hA' hK'
  let : Nonempty a.root := ⟨long⟩
  let : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
  let := hK'
  refine (exists_integral_relativeRootLength_reciprocal Q long hmax).elim fun t ht ↦ ?_
  have hcentreA := congrArg
    (fun H : Subgroup (S ⟶ G.X) ↦
      (Subgroup.center (C.preimage H)).map (C.proj.comp (C.preimage H).subtype))
    hA.symm
  constructor
  · intro hret d
    let ψ := associatedLatticeMap Q
      (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ)
    have hψ := mem_range_associatedLatticeMap_of_retained_iff Q long hmax t ht hret
    let N := d.cocharacterSignHom.range
    have hN := d.mem_range_cocharacterSignHom_iff
    have himage :=
      hcore long t ht hmax _ _ _ (associatedRootDatum Q) G' P' d ψ hψ N hN
    refine himage.elim fun eA h ↦ h.elim fun κ h ↦ h.elim fun f h ↦ ?_
    rcases h with ⟨heA, hκ, hf, hcompact, hfull⟩
    refine ⟨eA, κ, heA, fun x ↦ (heA _).symm.trans (congrArg (fun v : a ↦ (v : 𝔤)) (hκ x)), ?_⟩
    exact prescribed_cartan_map_on_embedded_subgroups G P hT d ϑ' hϑ' θ' hθ' B' hA'
      (κ.comp ψ) f hf N hN _ _ (hfull.trans hcentreA) hcompact
  · intro hret
    let : Q.IsNotG2 := Q.not_isG2_iff_isNotG2.mp (fun hG₂ ↦ hret (Or.inr hG₂))
    whnf
    intro d
    let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap
      (Q.corootSpan ℤ)
    have hψ := mem_range_associatedDualLatticeMap_iff Q long _
      (cast_integralNormalizedCorootForm Q long t ht)
    let N := d.cocharacterSignHom.range
    have hN := d.mem_range_cocharacterSignHom_iff
    have himage :=
      hcore long t ht hmax _ _ _ (associatedDualRootDatum Q long hmax) G' P' d ψ hψ N hN
    refine himage.elim fun eA h ↦ h.elim fun κ h ↦ h.elim fun f h ↦ ?_
    rcases h with ⟨heA, hκ, hf, hcompact, hfull⟩
    refine ⟨eA, κ, heA, fun x ↦ (heA _).symm.trans (congrArg (fun v : a ↦ (v : 𝔤)) (hκ x)), ?_⟩
    exact prescribed_cartan_map_on_embedded_subgroups G P hT d ϑ' hϑ' θ' hθ' B' hA'
      (κ.comp ψ) f hf N hN _ _ (hfull.trans hcentreA) hcompact

end Langlands.RealCoveringGroups
