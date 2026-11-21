import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualRationalCorootLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCocharacterSignMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactSignMap
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLatticeCommutator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanFromInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeCoverCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanSignKernel

/-! # The lattice description of the centre of the original covering Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance cartanLatticeCenterOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance cartanLatticeCenterGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance cartanLatticeCenterTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance cartanLatticeCenterSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance cartanLatticeCenterChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance cartanLatticeCenterLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance cartanLatticeCenterT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance cartanLatticeCenterSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance cartanLatticeCenterAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance cartanLatticeCenterFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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

local instance cartanLatticeCenterCocharComm (U : Grp (Over (Spec R))) [IsCommMonObj U.X] :
    CommGroup (CocharacterGroup R U) := inferInstanceAs (CommGroup (𝔾ₘ R ⟶ U))

open scoped Pointwise

private theorem mem_two_smul_top_iff {L : Type*} [AddCommGroup L] (x : L) :
    x ∈ (2 : ℤ) • (⊤ : Submodule ℤ L) ↔ ∃ y : L, (2 : ℤ) • y = x :=
  (Submodule.mem_smul_pointwise_iff_exists x (2 : ℤ) (⊤ : Submodule ℤ L)).trans
    ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩⟩

open scoped commutatorElement in
private theorem exists_sign_equiv_map_lattice_eq_center {L U V : Type*}
    [AddCommGroup L] [CommGroup U] [Group V]
    (B : LinearMap.BilinForm ℤ L) (H : Submodule ℤ L)
    (hH : ∀ x, x ∈ H ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (D : RealCoveringGroup.AlgebraicDoubleCover U V)
    (q : Multiplicative L →* U) (hq : Function.Surjective q)
    (hker : ∀ x, q (Multiplicative.ofAdd x) = 1 ↔ x ∈ (2 : ℤ) • (⊤ : Submodule ℤ L))
    (hcomm : ∀ (x y : L) (u v : V),
      D.proj u = q (Multiplicative.ofAdd x) → D.proj v = q (Multiplicative.ofAdd y) →
      ⁅u, v⁆ = D.z ^ B x y) :
    ∃ e : Multiplicative (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) ≃* U,
      (∀ x : L, e (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
        q (Multiplicative.ofAdd x)) ∧
      (H.map ((2 : ℤ) • (⊤ : Submodule ℤ L)).mkQ).toAddSubgroup.toSubgroup.map e.toMonoidHom =
        (Subgroup.center V).map D.proj := by
  obtain ⟨e, he, heZ⟩ := exists_sign_equiv_map_radical_eq_center B D q hq hker hcomm
  have hrad : (H.map ((2 : ℤ) • (⊤ : Submodule ℤ L)).mkQ).toAddSubgroup =
      (modTwoBilinForm B).ker.toAddSubgroup := by
    apply AddSubgroup.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hm := (mk_mem_modTwoBilinForm_ker B y).mpr ((hH y).mp hy)
      exact hxy ▸ hm
    · intro hx
      exact ⟨x, (hH x).mpr ((mk_mem_modTwoBilinForm_ker B x).mp hx), rfl⟩
  refine ⟨e, he, ?_⟩
  rw [hrad]
  exact heZ

open scoped Classical commutatorElement in
private theorem exists_coroot_quotient_equiv_of_endpoints
    {I X Y U V : Type*} [Fintype I] [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] [Group U] [Group V]
    (Q : RootPairing I ℚ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
    [Module.Free ℤ (Q.corootSpan ℤ)]
    (long : I) (t : I → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength Q long i = 1)
    (D : RealCoveringGroup.AlgebraicDoubleCover U V) (H : Subgroup U)
    [Finite H] (hsq : ∀ x : H, x ^ 2 = 1)
    (hcard : 2 ^ Module.finrank ℤ (Q.corootSpan ℤ) ≤ Nat.card H)
    (qA : Multiplicative (Q.corootSpan ℤ) →* U)
    (m : I → D.preimage H) (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hm : ∀ i, D.proj (m i : V) = qA (Multiplicative.ofAdd (Q.corootSpanMem ℤ i)))
    (metaplectic : I → Prop) (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m i, m j⁆ =
      if metaplectic i ∧ metaplectic j then (preimageCover D H).z ^ Q.pairingIn ℤ i j else 1) :
    let L := Q.corootSpan ℤ
    let L₂ := (2 : ℤ) • (⊤ : Submodule ℤ L)
    let ψ := associatedLatticeMap Q.flip (associatedDualScaling Q long : X →ₗ[ℚ] Y) L
    ∃ e : Multiplicative (L ⧸ L₂) ≃* H,
      (∀ x : L, (e (Multiplicative.ofAdd (Submodule.Quotient.mk x)) : U) =
        qA (Multiplicative.ofAdd x)) ∧
      (ψ.range.map L₂.mkQ).toAddSubgroup.toSubgroup.map e.toMonoidHom =
        (Subgroup.center (D.preimage H)).map (preimageCover D H).proj := by
  obtain ⟨q, hqval, hq⟩ := exists_surjective_latticeSignMap_of_endpoint_generation
    D H qA (Q.corootSpanMem ℤ) (closure_range_corootSpanMem_eq_top Q) m hgen
    (fun i ↦ (hm i).symm)
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := by
      intro u v
      obtain ⟨x, rfl⟩ := hq u
      obtain ⟨y, rfl⟩ := hq v
      rw [← map_mul, ← map_mul, mul_comm] }
  have hker (x : Q.corootSpan ℤ) :=
    (signHom_eq_one_iff_of_card_ge q hq hsq hcard x).trans (mem_two_smul_top_iff x).symm
  have hqm (i : I) : (preimageCover D H).proj (m i) =
      q (Multiplicative.ofAdd (Q.corootSpanMem ℤ i)) :=
    Subtype.ext ((hm i).trans (hqval _).symm)
  let form := integralNormalizedCorootForm Q long t ht
  let ψ := associatedLatticeMap Q.flip
    (associatedDualScaling Q long : X →ₗ[ℚ] Y) (Q.corootSpan ℤ)
  have hψ (x : Q.corootSpan ℤ) : x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ form x y :=
    mem_range_associatedDualLatticeMap_iff Q long form
      (cast_integralNormalizedCorootForm Q long t ht) x
  obtain ⟨e, he, heZ⟩ := exists_sign_equiv_map_lattice_eq_center
    form ψ.range hψ (preimageCover D H) q hq hker
    (commutatorElement_lattice_of_root_endpoints Q long t ht
      (preimageCover D H) q m hqm metaplectic hmeta hcomm)
  exact ⟨e, fun x ↦ (congrArg Subtype.val (he x)).trans (hqval _), heZ⟩

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
/-- Evaluation of coroots at minus one identifies the original compact Cartan
with the quotient of the coroot lattice by twice that lattice. In these
coordinates the centre image of the double cover is the reduction of
`2Γ(P) ∩ R∨`. The range of `associatedLatticeMap` describes this intersection
because `associatedDualScaling` is twice the normalized weight-to-coweight map.

Blueprint: unitary_shimura.original_cartan_lattice_center
-/
theorem exists_original_compact_cartan_lattice_center
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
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
      let L := Q.corootSpan ℤ
      let L₂ := (2 : ℤ) • (⊤ : Submodule ℤ L)
      ∀ (long : a.root),
        (∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) →
        let ψ := associatedLatticeMap Q.flip
          (associatedDualScaling Q long : _ →ₗ[ℚ] _) L
        ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
          (κ : L →ₗ[ℤ] Additive (CocharacterGroup R T[P]))
          (e : Multiplicative (L ⧸ L₂) ≃* M),
          (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
            (I := Chart T[P]) (J := Chart G)
            (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
              ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
          (∀ x, eA (cocharacterIntegralDifferential T[P] (κ x)) =
            ((x : Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) : a)) ∧
          (∀ x, (e (Multiplicative.ofAdd (Submodule.Quotient.mk x)) : S ⟶ G.X) =
            ((yonedaGrp.map P.arrow).app (op S)).hom (cocharacterRealMap (κ x).toMul (-1))) ∧
          (ψ.range.map L₂.mkQ).toAddSubgroup.toSubgroup.map e.toMonoidHom =
            (Subgroup.center (C.preimage M)).map (preimageCover C M).proj := by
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
  intro long hmax
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let Qr := IsKilling.rootSystem a
  let Q := Qr.restrictScalarsRat
  let Jtorus : (S ⟶ (T[P]).X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (op S)).hom
  let δ := (eA.toLinearMap.restrictScalars ℤ).comp (cocharacterIntegralDifferential T[P])
  have hδ : Function.Injective δ :=
    eA.injective.comp (cocharacterIntegralDifferential_injective T[P])
  have hδc (i : a.root) : δ (Additive.ofMul (c i)) = Qr.coroot i := by
    change eA (cocharacterTangent (c i)) = Qr.coroot i
    exact hcd i
  have hLift := exists_actual_rational_coroot_lift Qr δ hδ
    (fun i ↦ Additive.ofMul (c i)) hδc
  let κ := hLift.choose
  have hκδ := hLift.choose_spec.2.1
  have hκc := hLift.choose_spec.2.2
  let isMeta i := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
    sl2DoubleCover (F i)
  have hproj (i : a.root) : C.proj (prescribedRootElements hR i : E) =
      Jtorus (cocharacterRealMap (κ (Q.corootSpanMem ℤ i)).toMul (-1)) := by
    have he : (κ (Q.corootSpanMem ℤ i)).toMul = c i := congrArg Additive.toMul (hκc i)
    have hp := proj_prescribedRootElements_eq_cocharacter_neg_one G T[P] P.arrow hR
      i (c i) (hdc i) (f i) (hf i) (hdf i)
    exact hp.trans (congrArg (fun u : CocharacterGroup R T[P] ↦
      Jtorus (cocharacterRealMap u (-1))) he.symm)
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : Nonempty a.root := ⟨long⟩
  let hIrr : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
  let hRed : Q.IsReduced := rationalRootPairing_reduced Qr
  let hCryst : Q.IsCrystallographic := rationalRootPairing_crystallographic Qr
  have hmaxQ : ∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long) :=
    hmax
  have hLength := @exists_integral_relativeRootLength_reciprocal
    _ _ _ _ _ _ _ Q (inferInstanceAs (Fintype a.root)) hCryst hRed hIrr long hmaxQ
  refine hLength.elim fun t ht ↦ ?_
  have hmeta (i : a.root) : isMeta i ↔ ¬ (2 : ℤ) ∣ t i := by
    apply metaplectic_iff_odd_reciprocal_of_root_criterion Q Qr (Equiv.refl _)
      (fun i j ↦ (rationalRootPairing_pairingIn Qr i j).symm) long i hmaxQ (t i) (ht i)
    by_cases h : Qr.IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h i⟩
    · have hn := Qr.not_isG2_iff_isNotG2.mp h
      exact ⟨fun hm ↦ Or.inr ((hnotG2 hn i).mp hm),
        fun hm ↦ (hnotG2 hn i).mpr (hm.resolve_left h)⟩
  have hcard : 2 ^ Module.finrank ℤ (Q.corootSpan ℤ) ≤ Nat.card M := by
    let : CommGroup (S ⟶ (T[P]).X) := {
      (inferInstance : Group (S ⟶ (T[P]).X)) with
      mul_comm := realPoints_mul_comm T[P] hT }
    let N := (powMonoidHom (α := S ⟶ (T[P]).X) 2).ker
    have hN (x : S ⟶ (T[P]).X) : x ∈ N ↔ x ^ 2 = 1 := Iff.rfl
    have hMN := originalCompactCartan_eq_map_squareOne_of_involution G P hP.1 hT
      ϑ hϑ θ hθ B hA N hN
    have hcardN : Nat.card (N.map Jtorus) = Nat.card N := by
      have hJ : Function.Injective Jtorus := subgroupSchemePoints_injective G P S
      let e : N ≃ N.map Jtorus := Equiv.ofBijective (fun x : N ↦ Jtorus.subgroupMap N x)
        ⟨fun _ _ he ↦ Subtype.ext (hJ (congrArg (fun z : N.map Jtorus ↦ z.val) he)),
          Jtorus.subgroupMap_surjective N⟩
      exact Nat.card_congr e.symm
    have he := exists_rational_corootSpan_equiv Qr
    let e := he.choose
    have hr : Module.finrank ℤ (Q.corootSpan ℤ) = realPointsDimension (T[P]).X.left := by
      calc
        Module.finrank ℤ (Q.corootSpan ℤ) = Module.finrank ℤ (Qr.corootSpan ℤ) := e.finrank_eq
        _ = Module.finrank ℝ a := Qr.finrank_corootSpanIn_int
        _ = Module.finrank ℝ (Model T[P]) := eA.finrank_eq.symm
        _ = realPointsDimension (T[P]).X.left := Module.finrank_fin_fun ℝ
    calc
      2 ^ Module.finrank ℤ (Q.corootSpan ℤ) =
          2 ^ realPointsDimension (T[P]).X.left := congrArg (fun r : ℕ ↦ 2 ^ r) hr
      _ ≤ Nat.card N := pow_realPointsDimension_le_natCard_of_square_one T[P] hT N hN
      _ = Nat.card (N.map Jtorus) := hcardN.symm
      _ = Nat.card M := congrArg (fun H : Subgroup (S ⟶ G.X) ↦ Nat.card H) hMN.symm
  have hM := compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA
  let : Finite M := hM.1
  let : IsAddTorsionFree (Submodule.span ℚ (Set.range Qr.coroot)) :=
    IsAddTorsionFree.of_module_rat _
  let : Module.Free ℤ (Q.corootSpan ℤ) := Module.free_of_finite_type_torsion_free'
  let D := preimageCover C M
  have hz : D.z ^ 2 = 1 := by simpa only [pow_two] using D.z_mul_z
  have hcomm (i j : a.root) : ⁅prescribedRootElements hR i, prescribedRootElements hR j⁆ =
      if isMeta i ∧ isMeta j then D.z ^ Q.pairingIn ℤ i j else 1 := by
    exact commutatorElement_coroots_of_normalized Q long t ht D.z hz
      (prescribedRootElements hR) isMeta hmeta i j
      (commutatorElement_original_coroots_eq_normalized G T[P] P.arrow hT
        hR hC.isTopologicalDoubleCover hi eA χ c (fun α ↦ (hχ α).2) hχd hcd hdc
        f hf hdf F hd hF Q (rationalRootPairing_pairingIn Qr) long t ht hmeta hM.2 i j)
  let qA := Jtorus.comp (actualCocharacterSignHom T[P] κ)
  have hCentre := exists_coroot_quotient_equiv_of_endpoints Q long t ht C M hM.2 hcard
    qA (prescribedRootElements hR) hgen hproj isMeta hmeta hcomm
  dsimp only at hCentre
  refine ⟨eA, κ, ?_⟩
  refine hCentre.imp fun e h ↦ ?_
  exact ⟨heA, hκδ, h.1, h.2⟩

include hP hT ϑ hϑ hθ hA hc hC in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
/-- ABPTV Lemma 4.8 for the prescribed lifts in the original connected
double cover, obtained by reducing the normalized Section 3 commutator.

Blueprint: unitary_shimura.original_coroot_commutator
-/
theorem exists_original_prescribedRootElements_commutator_of_normalized
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap
              (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α)
                (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            ∀ (α β : a.root) (n : ℤ),
              (c β).hom.hom ≫ (χ α).hom.hom = (𝟙 (multiplicativeGroup R)) ^ n →
              ⁅m α, m β⁆ = if metaplectic α ∧ metaplectic β then (preimageCover C M).z ^ n
                else 1 := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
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
  obtain ⟨φ, rot, χ, c, f, F, hR, hχ, hχall, hc', hdc, hf, hdf, hF, hd, hi, _, hrest⟩ :=
    hroots
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hG
  obtain ⟨hnotG2, hG2, eA, _, hχd, hcd, _⟩ := hrest
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hc', hf, hdf, hd, hF, ?_⟩
  intro α β n hn
  let : Nonempty a.root := ⟨α⟩
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let Qr := IsKilling.rootSystem a
  let Q := Qr.restrictScalarsRat
  let hIrr : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
  let hRed : Q.IsReduced := rationalRootPairing_reduced Qr
  let hCryst : Q.IsCrystallographic := rationalRootPairing_crystallographic Qr
  obtain ⟨long, hmax⟩ := Finite.exists_max (α := a.root) (β := ℚ)
    (fun i ↦ Q.RootForm (Q.root i) (Q.root i))
  have hLength := @exists_integral_relativeRootLength_reciprocal
    _ _ _ _ _ _ _ Q (inferInstanceAs (Fintype a.root)) hCryst hRed hIrr long hmax
  refine hLength.elim fun t ht ↦ ?_
  let metaplectic i := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W)) sl2DoubleCover (F i)
  have hpair := rationalRootPairing_pairingIn Qr
  have hmeta (i : a.root) : metaplectic i ↔ ¬ (2 : ℤ) ∣ t i := by
    apply metaplectic_iff_odd_reciprocal_of_root_criterion Q Qr (Equiv.refl _)
      (fun i j ↦ (hpair i j).symm) long i hmax (t i) (ht i)
    by_cases h : Qr.IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h i⟩
    · have hnG2 := Qr.not_isG2_iff_isNotG2.mp h
      exact ⟨fun hm ↦ Or.inr ((hnotG2 hnG2 i).mp hm),
        fun hm ↦ (hnotG2 hnG2 i).mpr (hm.resolve_left h)⟩
  have hsq := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).2
  have hcomm := commutatorElement_original_coroots_eq_normalized G T[P] P.arrow hT
    hR hC.isTopologicalDoubleCover hi eA χ c (fun i ↦ (hχ i).2) hχd hcd hdc
    f hf hdf F hd hF Q hpair long t ht hmeta hsq α β
  let D := preimageCover C M
  have hz : D.z ^ 2 = 1 := by simpa only [pow_two] using D.z_mul_z
  have hn' : n = Q.pairingIn ℤ α β :=
    (algebraic_pairing_eq_pairingIn_of_tangent_comparisons T[P] Qr eA.toLinearMap
      α β (χ α) (c β) (hχd α) (hcd β) n hn).trans (hpair α β).symm
  rw [hn']
  exact commutatorElement_coroots_of_normalized Q long t ht D.z hz
    (prescribedRootElements hR) metaplectic hmeta α β hcomm

end Langlands.RealCoveringGroups
