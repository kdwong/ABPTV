import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualRationalCorootLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCartanImagesFromEndpoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualPositiveCartanFromCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TorusHomFromActualCocharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanFromInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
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

local instance actualCartanGeometryOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance actualCartanGeometryGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance actualCartanGeometryTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance actualCartanGeometrySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance actualCartanGeometryChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance actualCartanGeometryLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance actualCartanGeometryT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance actualCartanGeometrySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance actualCartanGeometryAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance actualCartanGeometryFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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


local instance actualCartanGeometryCocharComm (U : Grp (Over (Spec R))) [IsCommMonObj U.X] :
    CommGroup (CocharacterGroup R U) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ U))

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
/-- The original group supplies its own rational root system. For any source
realization and lattice map with the associated radical image, the actual torus
map is constructed and has both original centre images. No realization of the
original group's full integral root datum is assumed. -/
theorem exists_actual_cartan_images_from_geometric_data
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
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∀ (long : a.root) (t : a.root → ℤ)
        (ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1),
        (∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) →
        ∀ (J X' Y' : Type) [AddCommGroup X'] [AddCommGroup Y']
          [Module.Free ℤ Y'] [Module.Finite ℤ Y'] (D' : RootDatum J X' Y') (G' : Grp (Over (Spec R))) (P' : Subobject G')
          (d' : SplitRealRootDatum D' G' P') (ψ : Y' →ₗ[ℤ] Q.corootSpan ℤ),
          (∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm Q long t ht x y) →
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
                (C.proj.comp (C.preimage (subgroupSchemePoints G P S)).subtype)) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsCommMonObj (T[P]).X := hT.isCommMonObj
  let : CommGroup (CocharacterGroup R T[P]) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T[P]))
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  have hgeometry := exists_original_metaplectic_root_criterion (E := E) (W := W)
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  dsimp only at hgeometry
  obtain ⟨nA, nK, cA, cK, hcharts⟩ := hgeometry
  let := cA
  let := cK
  obtain ⟨hLA, hLK, hcomp, hcartan⟩ := hcharts
  let := hLA
  let := hLK
  let := hcomp
  obtain ⟨a, ha, hs, hsi, hrad, hroots⟩ := hcartan
  let := ha
  let := hrad
  obtain ⟨φ, rot, χ, c, f, F, hR, hχ, _, _, hdc, hf, hdf, hF, hd, hi, hneg, hrest⟩ := hroots
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hG
  obtain ⟨hnotG2, hG2, eA, heA, hχd, hcd, hgen⟩ := hrest
  refine ⟨a, ha, hR.2.2.2.2.1, inferInstance, ?_⟩
  dsimp only
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let Qr := IsKilling.rootSystem a
  let Q := Qr.restrictScalarsRat
  let Jtorus : (S ⟶ (T[P]).X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (op S)).hom
  have hAcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : A = Jtorus.range := hA
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ Jtorus.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ Jtorus.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T[P] hT p q).map Jtorus
  let δ := (eA.toLinearMap.restrictScalars ℤ).comp (cocharacterIntegralDifferential T[P])
  have hδ : Function.Injective δ :=
    eA.injective.comp (cocharacterIntegralDifferential_injective T[P])
  have hδc (i : a.root) : δ (Additive.ofMul (c i)) = Qr.coroot i := by
    change eA (cocharacterTangent (c i)) = Qr.coroot i
    exact hcd i
  have hLift := exists_actual_rational_coroot_lift Qr δ hδ
    (fun i ↦ Additive.ofMul (c i)) hδc
  refine hLift.elim fun κ hκ ↦ ?_
  rcases hκ with ⟨_, hκδ, hκc⟩
  let isMeta i := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
    sl2DoubleCover (F i)
  have hproj (i : a.root) : C.proj (prescribedRootElements hR i : E) =
      Jtorus (cocharacterRealMap (κ (Q.corootSpanMem ℤ i)).toMul (-1)) := by
    have he : (κ (Q.corootSpanMem ℤ i)).toMul = c i := congrArg Additive.toMul (hκc i)
    have hp := proj_prescribedRootElements_eq_cocharacter_neg_one G T[P] P.arrow hR
      i (c i) (hdc i) (f i) (hf i) (hdf i)
    exact hp.trans (congrArg (fun u : CocharacterGroup R T[P] ↦
      Jtorus (cocharacterRealMap u (-1))) he.symm)
  have hcomm (i j : a.root) : ⁅prescribedRootElements hR i, prescribedRootElements hR j⁆ =
      if isMeta i ∧ isMeta j then (preimageCover C M).z ^ Q.pairingIn ℤ i j else 1 := by
    have hp : Q.pairingIn ℤ i j = Qr.pairingIn ℤ i j := rationalRootPairing_pairingIn Qr i j
    have hcij := commutatorElement_original_endpoints_of_tangent_comparisons G T[P] P.arrow hT
      hR hC.isTopologicalDoubleCover hi hneg hAcomm eA χ c (fun α ↦ (hχ α).2) hχd hcd
      hdc f hf hdf F hd hF i j
    exact hcij.trans (congrArg (fun k : ℤ ↦
      if isMeta i ∧ isMeta j then (preimageCover C M).z ^ k else 1) hp.symm)
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hM (x) : x ∈ M ↔ x ∈ subgroupSchemePoints G P S ∧ x ^ 2 = 1 := by
    have hx := (cartanInvolution_inverts_splitCartan G P hP.1 hT ϑ hϑ θ hθ B hA).2 x
    rw [hA] at hx
    exact hx
  let sq : (S ⟶ (T[P]).X) →* (S ⟶ (T[P]).X) := {
    toFun := fun x ↦ x ^ 2
    map_one' := one_pow 2
    map_mul' := fun x y ↦ (show Commute x y from realPoints_mul_comm T[P] hT x y).mul_pow 2 }
  have hN (x) : x ∈ sq.ker ↔ x ^ 2 = 1 := Iff.rfl
  intro long t ht hmax
  let : Nonempty a.root := ⟨long⟩
  let : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
  have hmeta (i : a.root) : isMeta i ↔ ¬ (2 : ℤ) ∣ t i := by
    apply metaplectic_iff_odd_reciprocal_of_root_criterion Q Qr (Equiv.refl _)
      (fun i j ↦ (rationalRootPairing_pairingIn Qr i j).symm) long i hmax (t i) (ht i)
    by_cases h : Qr.IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h i⟩
    · have hn := Qr.not_isG2_iff_isNotG2.mp h
      exact ⟨fun hm ↦ Or.inr ((hnotG2 hn i).mp hm),
        fun hm ↦ (hnotG2 hn i).mpr (hm.resolve_left h)⟩
  intro J X' Y' hX hY hfree hfinite D' G' P' d' ψ hψ M' hM'
  let : IsAffineHom G'.X.hom := d'.algebraic.2.1
  let : IsAffine G'.X.left := isAffine_of_isAffineHom G'.X.hom
  let : IsClosedImmersion P'.arrow.hom.hom.left := d'.maximal.1
  let : IsAffine (T[P']).X.left := isAffine_of_isAffineHom P'.arrow.hom.hom.left
  let : Smooth (T[P']).X.hom := d'.split.smooth
  let : Smooth ((T[P']).X.left ↘ Spec R) := d'.split.smooth
  let k : Y' →ₗ[ℤ] Additive (CocharacterGroup R T[P]) := κ.comp ψ
  have htorus := @SplitRealRootDatum.exists_torusHom_of_actualCocharacters
    J X' Y' hX hY D' G' P' hfree hfinite d' T[P] hT.isCommMonObj k
  refine htorus.elim fun f' hf' ↦ ?_
  have hcTang (i : a.root) :
      eA (cocharacterTangent (κ (Q.corootSpanMem ℤ i)).toMul) = Qr.coroot i :=
    hκδ (Q.corootSpanMem ℤ i)
  have hpositive := actual_positiveCartan_image_of_coroot_comparison
    (L := Q.corootSpan ℤ) (I := a.root) (V := a)
    d' hT f' κ ψ (integralNormalizedCorootForm Q long t ht) hψ hf'
    (Q.corootSpanMem ℤ) Qr.coroot eA
    (RootPairing.IsRootSystem.span_coroot_eq_top (P := Qr)) hcTang
  have himages := actual_cartan_images_of_root_endpoints (X' := X') (Y' := Y') (E := E)
    Q long t ht (D' := D') (G := G) (G' := G') (T := P) (T' := P') hT κ d' f' ψ hf' hψ C M
    (prescribedRootElements hR) hgen hproj isMeta hmeta hcomm hM M' hM' sq.ker hN hpositive
  refine ⟨eA, κ, f', heA, ?_, ?_, ?_⟩
  · intro x
    exact hκδ x
  · intro y
    exact hf' y
  · exact himages

end Langlands.RealCoveringGroups


