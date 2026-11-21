import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedRootRotations
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup

/-!
# The coroot endpoint in the original compact intersection

The home node is `unitary_shimura.rank_one_coroot_comparison`, in
`RepresentationTheory.RealCoveringGroups`. The sources are the endpoint
membership in ABPTV (4.6) and the coroot value in (4.7), p. 711.

For an original cocharacter into the torus subgroup scheme, factorization
through its actual inclusion gives torus membership at minus one. The proved
diagonal comparison and Cartan intertwining then place the integrated
endpoint in the original compact intersection. The actual covering lift
and every normalized compact curve have their endpoints in Ma's original
preimage of that intersection. No endpoint membership is assumed.

## Conversion glossary

The algebraic subgroup is the existing categorical subobject; its point
subgroup is the existing `subgroupSchemePoints`. Its identification with
`borelThetaIntersection` is an explicit geometric hypothesis. The compact
intersection, covering preimage, lifted source rotation and normalized
curve predicate are the existing ones. The cocharacter differential
identity remains explicit, as in the diagonal comparison theorem.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local instance affineCorootEndpointSl2MinSmoothness :
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) (minSmoothness ℝ 3) (RealCoveringGroup.RealSL 2) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineCorootEndpointRealPointsTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾
local instance affineCorootEndpointRealPointsT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H (points ℝ 𝔾 ℝ)] [LieGroup I ∞ (points ℝ 𝔾 ℝ)]

local instance affineCorootEndpointMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance affineCorootEndpointCompleteSpace : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

variable (A : Subobject (Grp.mk (𝔾.asOver (Spec (.of ℝ)))))
  (f : CocharacterGroup (CommRingCat.of ℝ) (A : Grp (Over (Spec (.of ℝ)))))
  (θ : MulAut (points ℝ 𝔾 ℝ)) (B : Subgroup (points ℝ 𝔾 ℝ))
  (hA : subgroupSchemePoints (Grp.mk (𝔾.asOver (Spec (.of ℝ)))) A (specOver ℝ ℝ) =
    borelThetaIntersection θ B)
  (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
  (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (points ℝ 𝔾 ℝ))
  (hτ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
  (Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ)
  (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
  (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
    @Eq E (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X) (φ (sl2TangentLieEquiv X)))
  (hd : @Eq E (mfderiv 𝓘(ℝ, ℝ) I (cocharacterRealMap (f ≫ A.arrow)) (1 : ℝˣ) (1 : ℝ))
    (φ sl2H))

include hA hτ hΦ hdΦ hd

/-- The image of minus the identity belongs to the original compact intersection,
by the actual torus factorization and Cartan intertwining.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential :
    Φ (-1) ∈ compactCartanIntersection θ B := by
  change Φ (-1) ∈ borelThetaIntersection θ B ∧ Φ (-1) ∈ cartanFixedSubgroup θ
  constructor
  · rw [map_neg_one_eq_cocharacter_of_differential 𝔾 (f ≫ A.arrow) φ Φ hΦ hdΦ hd, ← hA]
    apply (mem_subgroupSchemePoints_iff _ A (specOver ℝ ℝ) _).mpr
    refine ⟨gmRealPoint (-1) ≫ f.hom.hom, ?_⟩
    change (gmRealPoint (-1) ≫ f.hom.hom) ≫ A.arrow.hom.hom =
      gmRealPoint (-1) ≫ (f.hom.hom ≫ A.arrow.hom.hom)
    exact Category.assoc _ _ _
  · simpa only [sl2Rotation_pi] using
      map_sl2Rotation_mem_cartanFixedSubgroup θ hθ hθi φ hτ Φ hΦ hdΦ Real.pi

/-- The actual covering rotation at pi lies in the original covering preimage
of the compact intersection; this membership is a conclusion.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem map_sl2RotationLift_pi_mem_preimage_compactCartanIntersection
    {U V : Type*} [Group U] [TopologicalSpace U] [Group V]
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) V)
    (F : U →* V) (hF : C.proj.comp F = Φ.comp q.proj) :
    F (sl2RotationLift q hq Real.pi) ∈ C.preimage (compactCartanIntersection θ B) := by
  change C.proj (F (sl2RotationLift q hq Real.pi)) ∈ compactCartanIntersection θ B
  have hp := DFunLike.congr_fun hF (sl2RotationLift q hq Real.pi)
  simp only [MonoidHom.comp_apply, sl2RotationLift_proj, sl2Rotation_pi] at hp
  rw [hp]
  exact map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential
    𝔾 A f θ B hA hθ hθi φ hτ Φ hΦ hdΦ hd

/-- Every actual normalized compact rotation has its prescribed endpoint in
the original covering preimage of the compact intersection.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem IsNormalizedRootRotation.pi_mem_preimage_compactCartanIntersection
    {V EK HK : Type*} [Group V] [TopologicalSpace V]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK}
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) V)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    (c : ℝ → C.preimage (cartanFixedSubgroup θ))
    (hc : IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) φ c)
    (hi : ContMDiff IK I ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)) :
    ((c Real.pi) : V) ∈ C.preimage (compactCartanIntersection θ B) := by
  apply (normalizedRootRotation_pi_mem_preimage_iff C (cartanFixedSubgroup θ)
    (compactCartanIntersection θ B) φ c hc hi Φ hΦ hdΦ).mpr
  exact map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential
    𝔾 A f θ B hA hθ hθi φ hτ Φ hΦ hdΦ hd

omit hA hτ in
/-- The projected endpoint of the normalized compact rotation is the value
at minus one of the given algebraic cocharacter in the ambient group.

Blueprint: unitary_shimura.rank_one_coroot_comparison
-/
theorem IsNormalizedRootRotation.project_pi_eq_cocharacter_neg_one
    {V EK HK : Type*} [Group V] [TopologicalSpace V]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} {K : Subgroup (points ℝ 𝔾 ℝ)}
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) V)
    [ChartedSpace HK (C.preimage K)]
    (c : ℝ → C.preimage K)
    (hc : IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ c)
    (hi : ContMDiff IK I ∞ (C.proj.comp (C.preimage K).subtype)) :
    C.proj (c Real.pi : V) = cocharacterRealMap (f ≫ A.arrow) (-1) := by
  change (C.proj.comp (C.preimage K).subtype) (c Real.pi) = _
  rw [hc.project_pi_eq_map_neg_one hi Φ hΦ hdΦ]
  exact map_neg_one_eq_cocharacter_of_differential 𝔾 (f ≫ A.arrow) φ Φ hΦ hdΦ hd

end Langlands.RealCoveringGroups
