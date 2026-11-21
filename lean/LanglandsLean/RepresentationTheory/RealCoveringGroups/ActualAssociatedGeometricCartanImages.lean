import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualTorusMapUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualGeometricCartanImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualAssociatedLatticeImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)
local instance actualAssociatedCocharacterCommGroup (U : Grp (Over (Spec R)))
    [IsCommMonObj U.X] : CommGroup (CocharacterGroup R U) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ U))

local instance actualAssociatedGeometryOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance actualAssociatedGeometryGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance actualAssociatedGeometryTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance actualAssociatedGeometrySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance actualAssociatedGeometryChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance actualAssociatedGeometryLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance actualAssociatedGeometryT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance actualAssociatedGeometrySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance actualAssociatedGeometryAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance actualAssociatedGeometryFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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

local instance actualAssociatedGeometryCocharComm (U : Grp (Over (Spec R))) [IsCommMonObj U.X] :
    CommGroup (CocharacterGroup R U) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ U))

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra in
/-- The original group supplies its own rational root system. For any source
realization and lattice map with the associated radical image, the actual torus
map is constructed and has both original centre images. No realization of the
original group's full integral root datum is assumed. -/
theorem exists_actual_associated_cartan_images_retained
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    :
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    letI : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth (T[P]).X.hom := hT.smooth
    letI : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    letI : IsCommMonObj (T[P]).X := hT.isCommMonObj
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      letI := ha
      letI := htri
      letI := hkill
      letI : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      letI : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      letI : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      letI : IsScalarTower ℚ ℝ (Module.Dual ℝ a) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      let ψ := associatedLatticeMap Q
        (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ)
      ∀ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)),
        ((∀ i, relativeRootLength Q long i = 1) ∨ Q.IsG2) →
        ∀ (G' : Grp (Over (Spec R))) (P' : Subobject G')
          (d' : SplitRealRootDatum (associatedRootDatum Q) G' P'),
          ∀ (M' : Subgroup (S ⟶ (T[P']).X)), (∀ p, p ∈ M' ↔ p ^ 2 = 1) →
          ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
            (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P])) (f' : T[P'] ⟶ T[P]),
            (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
              (I := Chart T[P]) (J := Chart G)
              (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
                ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
            (∀ x, eA (cocharacterIntegralDifferential T[P] (κ x)) =
              ((x : Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) : a)) ∧
            (∀ y, d'.cocharacter y ≫ f' = (κ (ψ y)).toMul) ∧
            (M'.map (((yonedaGrp.map P.arrow).app (op S)).hom.comp
              ((yonedaGrp.map f').app (op S)).hom) =
              (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
            ((((yonedaGrp.map P.arrow).app (op S)).hom.comp
              ((yonedaGrp.map f').app (op S)).hom).range =
              (Subgroup.center (C.preimage (subgroupSchemePoints G P S))).map
                (C.proj.comp (C.preimage (subgroupSchemePoints G P S)).subtype)) ∧
            ∀ g : T[P'] ⟶ T[P],
              (∀ y, d'.cocharacter y ≫ g = (κ (ψ y)).toMul) → g = f' := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsCommMonObj (T[P]).X := hT.isCommMonObj
  have hgeometry := exists_actual_cartan_images_from_geometric_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  dsimp only at hgeometry
  obtain ⟨a, ha, htri, hkill, hcore⟩ := hgeometry
  refine ⟨a, ha, htri, hkill, ?_⟩
  dsimp only
  letI := ha
  letI := htri
  letI := hkill
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm
    G hG ϑ hϑ θ hθ hc
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsScalarTower ℚ ℝ (Module.Dual ℝ a) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let Q := (IsKilling.rootSystem a).restrictScalarsRat
  let ψ := associatedLatticeMap Q (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ)
  intro long hmax hret G' P' d' M' hM'
  let : Nonempty a.root := ⟨long⟩
  let : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
  have hrec : ∃ t : a.root → ℤ, ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1 :=
    exists_integral_relativeRootLength_reciprocal Q long hmax
  let t : a.root → ℤ := hrec.choose
  have ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1 := hrec.choose_spec
  let : Module.Free ℤ (associatedCocharacterLattice Q
      (associatedScaling : _ ≃ₗ[ℚ] _).toLinearMap (Q.corootSpan ℤ)) := by
    let : IsAddTorsionFree (Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) :=
      IsAddTorsionFree.of_module_rat _
    exact Module.free_of_finite_type_torsion_free'
  have himages := hcore long t ht hmax _ _ _ (associatedRootDatum Q) G' P' d' ψ
    (mem_range_associatedLatticeMap_of_retained_iff Q long hmax t ht hret) M' hM'
  let eA := himages.choose
  let κ := himages.choose_spec.choose
  let f := himages.choose_spec.choose_spec.choose
  have hproperties := himages.choose_spec.choose_spec.choose_spec
  refine ⟨eA, κ, f, hproperties.1, hproperties.2.1, hproperties.2.2.1,
    hproperties.2.2.2.1, hproperties.2.2.2.2, ?_⟩
  intro g hg
  exact d'.torusHom_eq_of_prescribed_actualCocharacters hT (κ.comp ψ) g f hg
    hproperties.2.2.1

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra in
/-- The original group supplies its own rational root system. For any source
realization and lattice map with the associated radical image, the actual torus
map is constructed and has both original centre images. No realization of the
original group's full integral root datum is assumed. -/
theorem exists_actual_associated_cartan_images_dual
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    :
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    letI : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth (T[P]).X.hom := hT.smooth
    letI : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
    letI : IsCommMonObj (T[P]).X := hT.isCommMonObj
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      letI := ha
      letI := htri
      letI := hkill
      letI : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      letI : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      letI : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      letI : IsScalarTower ℚ ℝ (Module.Dual ℝ a) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ (long : a.root)
        (hmax : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long))
        (hnot : Q.IsNotG2),
        letI := hnot
        letI : Nonempty a.root := ⟨long⟩
        letI := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm
          G hG ϑ hϑ θ hθ hc
        letI : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
        let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)
        ∀ (G' : Grp (Over (Spec R))) (P' : Subobject G')
          (d' : SplitRealRootDatum (associatedDualRootDatum Q long hmax) G' P'),
          ∀ (M' : Subgroup (S ⟶ (T[P']).X)), (∀ p, p ∈ M' ↔ p ^ 2 = 1) →
          ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
            (κ : Q.corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T[P])) (f' : T[P'] ⟶ T[P]),
            (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
              (I := Chart T[P]) (J := Chart G)
              (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
                ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
            (∀ x, eA (cocharacterIntegralDifferential T[P] (κ x)) =
              ((x : Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) : a)) ∧
            (∀ y, d'.cocharacter y ≫ f' = (κ (ψ y)).toMul) ∧
            (M'.map (((yonedaGrp.map P.arrow).app (op S)).hom.comp
              ((yonedaGrp.map f').app (op S)).hom) =
              (Subgroup.center (C.preimage M)).map (C.proj.comp (C.preimage M).subtype)) ∧
            ((((yonedaGrp.map P.arrow).app (op S)).hom.comp
              ((yonedaGrp.map f').app (op S)).hom).range =
              (Subgroup.center (C.preimage (subgroupSchemePoints G P S))).map
                (C.proj.comp (C.preimage (subgroupSchemePoints G P S)).subtype)) ∧
            ∀ g : T[P'] ⟶ T[P],
              (∀ y, d'.cocharacter y ≫ g = (κ (ψ y)).toMul) → g = f' := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsCommMonObj (T[P]).X := hT.isCommMonObj
  have hgeometry := exists_actual_cartan_images_from_geometric_data
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  dsimp only at hgeometry
  obtain ⟨a, ha, htri, hkill, hcore⟩ := hgeometry
  refine ⟨a, ha, htri, hkill, ?_⟩
  dsimp only
  letI := ha
  letI := htri
  letI := hkill
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm
    G hG ϑ hϑ θ hθ hc
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let : IsScalarTower ℚ ℝ a := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsScalarTower ℚ ℝ (Module.Dual ℝ a) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let Q := (IsKilling.rootSystem a).restrictScalarsRat
  intro long hmax hnot
  letI := hnot
  let : Nonempty a.root := ⟨long⟩
  let : Q.IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
  let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long).toLinearMap (Q.corootSpan ℤ)
  intro G' P' d' M' hM'
  have hrec : ∃ t : a.root → ℤ, ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1 :=
    exists_integral_relativeRootLength_reciprocal Q long hmax
  let t : a.root → ℤ := hrec.choose
  have ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1 := hrec.choose_spec
  have himages := hcore long t ht hmax _ _ _ (associatedDualRootDatum Q long hmax) G' P' d' ψ
    (mem_range_associatedDualLatticeMap_iff Q long _ (cast_integralNormalizedCorootForm Q long t ht)) M' hM'
  let eA := himages.choose
  let κ := himages.choose_spec.choose
  let f := himages.choose_spec.choose_spec.choose
  have hproperties := himages.choose_spec.choose_spec.choose_spec
  refine ⟨eA, κ, f, hproperties.1, hproperties.2.1, hproperties.2.2.1,
    hproperties.2.2.2.1, hproperties.2.2.2.2, ?_⟩
  intro g hg
  exact d'.torusHom_eq_of_prescribed_actualCocharacters hT (κ.comp ψ) g f hg
    hproperties.2.2.1

end Langlands.RealCoveringGroups




