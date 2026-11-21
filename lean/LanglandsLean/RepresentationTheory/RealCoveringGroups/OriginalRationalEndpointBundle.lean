import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootDatumComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoweightRootDatumPairing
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
local instance endpointBundleOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩
local instance endpointBundleGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance endpointBundleSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h
local instance endpointBundleTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left
local instance endpointBundleCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local instance endpointBundleLie (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
local instance endpointBundleT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (S ⟶ G.X) := realPoints_t2Space G.X.left
local instance endpointBundleFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance
local instance endpointBundleMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (G : Grp (Over (Spec R))) (A : Subobject G)
variable [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine ((Subobject.underlying.obj A)).X.left] [Smooth ((Subobject.underlying.obj A)).X.hom]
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


variable [GeometricallyConnected (G.X.left ↘ Spec R)]
    [(IsKilling.rootSystem a).IsReduced] [(IsKilling.rootSystem a).IsIrreducible]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical commutatorElement in
/-- Original geometric root data produce compatible coroot projections,
metaplectic parity, and the rational-root-system endpoint commutator. The root
index equivalence and its Cartan matrix comparison are constructed, not assumed. -/
theorem exists_original_rational_endpoint_bundle
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C B K M θ hθ hθi a φ rot)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (C.preimage K).subtype))
    (ha : ∀ v : a, mulAutDifferential θ hθ hθi (v : Tangent G) = -(v : Tangent G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : S ⟶ G.X) v)
    (eA : Tangent (Subobject.underlying.obj A) ≃ₗ[ℝ] a)
    (χ : a.root → CharacterGroup R (Subobject.underlying.obj A)) (c : a.root → CocharacterGroup R (Subobject.underlying.obj A))
    (hχ : let : A.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w A.arrow.hom.hom⟩
      ∀ α, IsAlgebraicAdjointWeight G.X.left ((Subobject.underlying.obj A)).X.left A.arrow.hom.hom.left (χ α) (φ α sl2E))
    (hχd : ∀ α v, characterTangentFunctional (Subobject.underlying.obj A) (χ α) v = α.1 (eA v))
    (hcd : ∀ β, eA (mfderiv 𝓘(ℝ, ℝ) (Chart (Subobject.underlying.obj A)) (cocharacterRealMap (c β))
      (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot β.1)
    (hdc : ∀ β, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c β ≫ A.arrow))
      (1 : ℝˣ) (1 : ℝ) = φ β sl2H)
    (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
    (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
    (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
    {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (d : SplitRealRootDatum (rootDatumOnCoweightLattice P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl) G A)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G A S)
    (hcompact : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hχne : ∀ α, χ α ≠ (0 : (Subobject.underlying.obj A) ⟶ 𝔾ₘ R))
    (hχall : letI : A.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w A.arrow.hom.hom⟩
      ∀ ξ : CharacterGroup R (Subobject.underlying.obj A), ξ ≠ (0 : (Subobject.underlying.obj A) ⟶ 𝔾ₘ R) →
        (∃ v : Tangent G, v ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left ((Subobject.underlying.obj A)).X.left A.arrow.hom.hom.left ξ v) →
        ∃ α, χ α = ξ)
    (hc : ∀ α, IsAlgebraicCoroot A.arrow (χ α) (c α))
    (long : I) (t : I → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (hmax : ∀ i, P.RootForm (P.root i) (P.root i) ≤ P.RootForm (P.root long) (P.root long))
    (hnotG2 : (IsKilling.rootSystem a).IsNotG2 → ∀ α,
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α) ↔
        ∀ β, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β ≤
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α)
    (hG2 : (IsKilling.rootSystem a).IsG2 → ∀ α,
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α)) :
    ∃ r : I ≃ a.root,
      (∀ i, d.cocharacter (P.corootSpanMem ℤ i) = c (r i)) ∧
      (∀ i, C.proj (prescribedRootElements hR (r i) : E) =
        ((yonedaGrp.map A.arrow).app (op S)).hom
          (cocharacterRealMap (d.cocharacter (P.corootSpanMem ℤ i)) (-1))) ∧
      (∀ i, IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F (r i)) ↔ ¬ (2 : ℤ) ∣ t i) ∧
      (∀ i j, ⁅prescribedRootElements hR (r i), prescribedRootElements hR (r j)⁆ =
        if IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F (r i)) ∧
          IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F (r j))
        then (preimageCover C M).z ^ P.pairingIn ℤ i j else 1) := by
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth (((Subobject.underlying.obj A)).X.left ↘ Spec R) := ‹Smooth ((Subobject.underlying.obj A)).X.hom›
  have hχ' : ∀ α, χ α ≠ (0 : (Subobject.underlying.obj A) ⟶ 𝔾ₘ R) ∧
      ∃ v : Tangent G, v ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left ((Subobject.underlying.obj A)).X.left A.arrow.hom.hom.left (χ α) v := by
    intro α
    exact ⟨hχne α, φ α sl2E,
      (sl2Hom_imageTriple (φ α) ((hR.2.2.2.2.2 α).1.2.1)).e_ne_zero, hχ α⟩
  obtain ⟨r, hrχ, hrc, hrpair⟩ := d.exists_original_root_comparison
    ϑ hϑ θ hreal B hA hcompact a eA χ c hχ' hχall hc hχd hcd
  have hpairs (i j : I) : (IsKilling.rootSystem a).pairingIn ℤ (r i) (r j) =
      P.pairingIn ℤ i j := by
    rw [← hrpair]
    exact rootDatumOnCoweightLattice_root_coroot_pairing P (P.corootSpan ℤ)
      (corootSpan_le_integralCoweightLattice P) le_rfl i j
  refine ⟨r, hrc, ?_, ?_, ?_⟩
  · intro i
    have hc' : d.cocharacter (P.corootSpanMem ℤ i) = c (r i) := hrc i
    have he := congrArg (fun k : CocharacterGroup R (Subobject.underlying.obj A) ↦
      ((yonedaGrp.map A.arrow).app (op S)).hom (cocharacterRealMap k (-1))) hc'
    exact (proj_prescribedRootElements_eq_cocharacter_neg_one G (Subobject.underlying.obj A)
      A.arrow hR (r i) (c (r i)) (hdc (r i)) (f (r i)) (hf (r i)) (hdf (r i))).trans he.symm
  · intro i
    apply metaplectic_iff_odd_reciprocal_of_root_criterion P (IsKilling.rootSystem a)
      r hpairs long i hmax (t i) (ht i)
    by_cases h : (IsKilling.rootSystem a).IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h (r i)⟩
    · have hn := (IsKilling.rootSystem a).not_isG2_iff_isNotG2.mp h
      simpa only [h, false_or] using hnotG2 hn (r i)
  · intro i j
    rw [← hpairs]
    exact commutatorElement_original_endpoints_of_tangent_comparisons G (Subobject.underlying.obj A)
      A.arrow d.split hR hp hi ha hAcomm eA χ c hχ hχd hcd hdc f hf hdf F hd hF (r i) (r j)

end Langlands.RealCoveringGroups



