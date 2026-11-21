import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity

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
local instance endpointComparisonOver (G : Grp (Over (Spec R))) : G.X.left.Over (Spec R) :=
  ⟨G.X.hom⟩
local instance endpointComparisonGrp (G : Grp (Over (Spec R))) : GrpObj (G.X.left.asOver (Spec R)) := G.grp
local instance endpointComparisonSmooth (G : Grp (Over (Spec R))) [h : Smooth G.X.hom] :
    Smooth (G.X.left ↘ Spec R) := h
local instance endpointComparisonTopology (G : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ G.X) :=
  realPointsTopology G.X.left
local instance endpointComparisonCharts (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (S ⟶ G.X) :=
  realPointsChartedSpace G.X.left
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local instance endpointComparisonLie (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : LieGroup (Chart G) ∞ (S ⟶ G.X) := realPoints_lieGroup G.X.left
local instance endpointComparisonT2 (G : Grp (Over (Spec R))) [IsAffine G.X.left] :
    T2Space (S ⟶ G.X) := realPoints_t2Space G.X.left
local instance endpointComparisonFinite (G : Grp (Over (Spec R))) [IsAffine G.X.left]
    [Smooth G.X.hom] : FiniteDimensional ℝ (Tangent G) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension G.X.left) → ℝ)
  infer_instance
local instance endpointComparisonMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

set_option backward.isDefEq.respectTransparency false in
omit [IsAffine T.X.left] [Smooth T.X.hom] [IsTriangularizable ℝ a (Tangent G)] in
/-- The prescribed lifted endpoint projects to the original cocharacter
at minus one, as a consequence of the original rank-one differential data. -/
theorem proj_prescribedRootElements_eq_cocharacter_neg_one
    (j : T ⟶ G)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (β : a.root) (c : CocharacterGroup R T)
    (hdc : mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ j)) (1 : ℝˣ) (1 : ℝ) =
      φ β sl2H)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    C.proj (prescribedRootElements hR β : E) =
      ((yonedaGrp.map j).app (op S)).hom (cocharacterRealMap c (-1)) := by
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  have h := (hR.2.2.2.2.2 β).2.1.project_pi_eq_map_neg_one
    (hR.2.2.2.2.2 β).1.1 f hf hdf
  change C.proj (prescribedRootElements hR β : E) = f (-1) at h
  exact h.trans (map_neg_one_eq_cocharacter_of_differential G.X.left (c ≫ j) (φ β) f hf hdf hdc)

set_option backward.isDefEq.respectTransparency false in
omit [Smooth T.X.hom] [IsTriangularizable ℝ a (Tangent G)] in
/-- The actual algebraic adjoint weight supplies the upper-root action at
the prescribed endpoint; no separate projected-endpoint identity is assumed. -/
theorem lieAdjoint_prescribedRootElement_eq_algebraicWeight
    (j : T ⟶ G) (hT : IsSplitTorus ℝ T)
    (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ rot)
    (α β : a.root) (χ : CharacterGroup R T) (c : CocharacterGroup R T)
    (hχ : let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
      IsAlgebraicAdjointWeight G.X.left T.X.left j.hom.hom.left χ (φ α sl2E))
    (hdc : mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ j)) (1 : ℝˣ) (1 : ℝ) =
      φ β sl2H)
    (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f)
    (hdf : ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ β (sl2TangentLieEquiv v)) :
    LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR β : E))
      (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E := by
  let : j.hom.hom.left.IsOver (Spec R) := ⟨Over.w j.hom.hom⟩
  let : IsMonHom (j.hom.hom.left.asOver (Spec R)) := inferInstanceAs (IsMonHom j.hom.hom)
  rw [proj_prescribedRootElements_eq_cocharacter_neg_one G T j hR β c hdc f hf hdf]
  exact (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left T.X.left j.hom.hom.left hT χ
    (φ α sl2E)).mpr hχ (cocharacterRealMap c (-1))

end Langlands.RealCoveringGroups





