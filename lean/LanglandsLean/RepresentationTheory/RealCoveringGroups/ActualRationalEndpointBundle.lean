import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualRationalCorootLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootPairingComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootCommutatorNormalizedForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity

/-!
# Original prescribed endpoints and algebraic cocharacters

The projection of a prescribed half rotation is derived from its actual
rank-one homomorphism and the ambient differential of the original algebraic
cocharacter. It is not introduced as an additional endpoint hypothesis.
Home entry: `unitary_shimura.root_endpoint_and_weyl_comparisons`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
abbrev actualEndpointBundleOver := fun G ↦ @RealGroupPoints.over G
abbrev actualEndpointBundleGrp := fun G ↦ @RealGroupPoints.groupObject G
abbrev actualEndpointBundleSmooth := fun G ↦ @RealGroupPoints.smooth G
abbrev actualEndpointBundleTopology := fun G ↦ @RealGroupPoints.topology G
abbrev actualEndpointBundleCharts := fun G ↦ @RealGroupPoints.charts G
attribute [local instance] actualEndpointBundleOver actualEndpointBundleGrp
  actualEndpointBundleSmooth actualEndpointBundleTopology actualEndpointBundleCharts
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
abbrev actualEndpointBundleLie := fun G ↦ @RealGroupPoints.lieGroup G
abbrev actualEndpointBundleT2 := fun G ↦ @RealGroupPoints.hausdorff G
attribute [local instance] actualEndpointBundleLie actualEndpointBundleT2
local instance actualEndpointBundleFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance

variable (G T : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine T.X.left] [Smooth T.X.hom]
  {E : Type*} [Group E] [TopologicalSpace E]
  {C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E}
  {B K M : Subgroup (S ⟶ G.X)} {θ : MulAut (S ⟶ G.X)}
  {hθ : ContMDiff (Chart G) (Chart G) ∞ θ} {hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K)]
  [LieGroup IK ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  {a : LieSubalgebra ℝ (Tangent G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (Tangent G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G}
  {rot : a.root → ℝ → C.preimage K}


variable [IsTopologicalGroup E] [IsKilling ℝ (Tangent G)] [HasCentralRadical ℝ (Tangent G)]
  {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]


variable [IsCommMonObj T.X] [Smooth (T.X.left ↘ Spec R)]
    [(IsKilling.rootSystem a).IsReduced] [(IsKilling.rootSystem a).IsIrreducible]
local instance actualEndpointCocharComm : CommGroup (CocharacterGroup R T) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ T))
local instance actualEndpointRatCartan : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
local instance actualEndpointRatDual : Module ℚ (Module.Dual ℝ a) :=
  Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical commutatorElement in
/-- The original Lie root system supplies its rational coroot lattice, its
injective actual-cocharacter lift, and its root endpoint formulas. No original
root-datum realization or integral saturation equality is assumed. -/
theorem exists_actual_rational_endpoint_bundle
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : S ⟶ G.X) v)
    (eA : Tangent T ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T)
    (hχ : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional T (χ α) v = α.1 (eA v))
    (hcd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c β))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1)
    (hdc : ∀ β, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c β ≫ j))
      (1 : ℝˣ) (1 : ℝ) = φ β sl2H)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
    (long : a.root) (t : a.root → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength ((IsKilling.rootSystem a).restrictScalarsRat) long i = 1)
    (hmax : ∀ i, (((IsKilling.rootSystem a).restrictScalarsRat)).RootForm ((((IsKilling.rootSystem a).restrictScalarsRat)).root i) ((((IsKilling.rootSystem a).restrictScalarsRat)).root i) ≤
      (((IsKilling.rootSystem a).restrictScalarsRat)).RootForm ((((IsKilling.rootSystem a).restrictScalarsRat)).root long) ((((IsKilling.rootSystem a).restrictScalarsRat)).root long))
    (hnotG2 : (IsKilling.rootSystem a).IsNotG2 → ∀ α,
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α) ↔
        ∀ β, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β ≤
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α)
    (hG2 : (IsKilling.rootSystem a).IsG2 → ∀ α,
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α)) :
    ∃ κ : (((IsKilling.rootSystem a).restrictScalarsRat)).corootSpan ℤ →ₗ[ℤ] Additive (CocharacterGroup R T),
      Function.Injective κ ∧
      (∀ x, eA (cocharacterIntegralDifferential T (κ x)) =
        ((x : Submodule.span ℚ (Set.range (IsKilling.rootSystem a).coroot)) : a)) ∧
      (∀ i, (κ ((((IsKilling.rootSystem a).restrictScalarsRat)).corootSpanMem ℤ i)).toMul = c i) ∧
      (∀ i, C.proj (prescribedRootElements hR i : E) =
        ((yonedaGrp.map j).app (op S)).hom
          (cocharacterRealMap (κ ((((IsKilling.rootSystem a).restrictScalarsRat)).corootSpanMem ℤ i)).toMul (-1))) ∧
      (∀ i, IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F i) ↔ ¬ (2 : ℤ) ∣ t i) ∧
      (∀ i j, ⁅prescribedRootElements hR i, prescribedRootElements hR j⁆ =
        if IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F i) ∧
          IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F j)
        then (preimageCover C M).z ^ (((IsKilling.rootSystem a).restrictScalarsRat)).pairingIn ℤ i j else 1) := by
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Nonempty a.root := ⟨long⟩
  let : (((IsKilling.rootSystem a).restrictScalarsRat)).IsIrreducible := rationalRootPairing_isIrreducible (IsKilling.rootSystem a)
  let Q : RootPairing a.root ℝ (Module.Dual ℝ a) a := IsKilling.rootSystem a
  let δ : Additive (CocharacterGroup R T) →ₗ[ℤ] a :=
    (eA.toLinearMap.restrictScalars ℤ).comp (cocharacterIntegralDifferential T)
  let c₀ (i : a.root) : Additive (CocharacterGroup R T) := Additive.ofMul (c i)
  have hδ : Function.Injective δ :=
    eA.injective.comp (cocharacterIntegralDifferential_injective T)
  have hδc (i : a.root) : δ (c₀ i) = Q.coroot i := hcd i
  have hQ : Q.IsRootSystem := inferInstanceAs ((IsKilling.rootSystem a).IsRootSystem)
  have hCr : Q.IsCrystallographic := inferInstanceAs ((IsKilling.rootSystem a).IsCrystallographic)
  have hLift := @exists_actual_rational_coroot_lift a.root (Module.Dual ℝ a) a
    (Additive (CocharacterGroup R T)) inferInstance inferInstance inferInstance inferInstance
    inferInstance Q hQ hCr δ hδ c₀ hδc
  obtain ⟨κ, hκ, hκδ, hκc⟩ := hLift
  have hκc' (i : a.root) : (κ (Q.restrictScalarsRat.corootSpanMem ℤ i)).toMul = c i :=
    congrArg (fun x : Additive (CocharacterGroup R T) ↦ x.toMul) (hκc i)
  refine ⟨κ, hκ, hκδ, hκc', ?_, ?_, ?_⟩
  · intro i
    have he := congrArg (fun k : CocharacterGroup R T ↦
      ((yonedaGrp.map j).app (op S)).hom (cocharacterRealMap k (-1))) (hκc' i)
    exact (proj_prescribedRootElements_eq_cocharacter_neg_one G T j hR i (c i)
      (hdc i) (f i) (hf i) (hdf i)).trans he.symm
  · intro i
    apply metaplectic_iff_odd_reciprocal_of_root_criterion ((IsKilling.rootSystem a).restrictScalarsRat) (IsKilling.rootSystem a)
      (Equiv.refl _) (fun i j ↦ (rationalRootPairing_pairingIn (IsKilling.rootSystem a) i j).symm)
      long i hmax (t i) (ht i)
    by_cases h : (IsKilling.rootSystem a).IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h i⟩
    · have hn := (IsKilling.rootSystem a).not_isG2_iff_isNotG2.mp h
      exact ⟨fun hm ↦ Or.inr ((hnotG2 hn i).mp hm),
        fun hm ↦ (hnotG2 hn i).mpr (hm.resolve_left h)⟩
  · intro i k
    simpa only [rationalRootPairing_pairingIn] using
      commutatorElement_original_endpoints_of_tangent_comparisons G T j hT
        hR hp hi ha hAcomm eA χ c hχ hχd hcd hdc f hf hdf F hd hF i k

end Langlands.RealCoveringGroups


