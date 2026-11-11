import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2HalfRotationDiagonal

/-!
# The actual rank-one endpoint in a smooth representation

The home node is `unitary_shimura.sl2_half_rotation_diagonal`, in
`RepresentationTheory.RealCoveringGroups`. The source is the diagonal
comparison and its evaluation at minus one in ABPTV (4.7), p. 711.

The original integrated rank-one map sends minus the identity to a group
element whose image in every actual smooth finite-dimensional complex
representation is the imaginary diagonal exponential. The proof compares
the actual matrix rotation with the original universal rotation and uses
their full differential, the existing representation-exponential theorem,
and the proved half-rotation identity.

## Conversion glossary

The universal cover, matrix group, smooth representation, its actual
differential and the continuous endomorphism conversion are the existing
ones. The conclusion is an equality of endomorphisms of the original
representation space. It does not construct an algebraic cocharacter or
assume algebraicity of the smooth rank-one map.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [IG.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG ∞ G] [T2Space G]

local instance rankOneHalfRotationMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem universalRankOneRotation_eq_map_sl2Rotation
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) :
    (fun t : ℝ ↦ universalRankOneHom φ (sl2UniversalRotation t)) =
      fun t ↦ Φ (sl2Rotation t) := by
  have hdright : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ Φ (sl2Rotation t)) 0 1)
      (φ sl2CompactGenerator) :=
    (mfderiv_map_sl2Rotation Φ hΦ).trans
      ((hdΦ _).trans (congrArg φ (sl2TangentLieEquiv.apply_symm_apply _)))
  apply smooth_oneParameter_eq_of_mfderiv_eq
    ((contMDiff_universalRankOneHom φ).comp contMDiff_sl2UniversalRotation)
    (hΦ.comp contMDiff_sl2Rotation)
  · simp only [Function.comp_apply, sl2UniversalRotation_zero, map_one]
  · simp only [Function.comp_apply, sl2Rotation_zero, map_one]
  · intro s t
    simp only [Function.comp_apply, sl2UniversalRotation_add, map_mul]
  · intro s t
    simp only [Function.comp_apply, sl2Rotation_add, map_mul]
  · change @Eq EG
      (mfderiv 𝓘(ℝ, ℝ) IG
        (fun t ↦ universalRankOneHom φ (sl2UniversalRotation t)) 0 1)
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ Φ (sl2Rotation t)) 0 1)
    exact (mfderiv_universalRankOneRotation φ).trans hdright.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The actual image of minus the identity under an integrated rank-one map has
the imaginary diagonal exponential in every actual smooth finite-dimensional complex
representation, with the original representation differential.

Blueprint: unitary_shimura.sl2_half_rotation_diagonal
-/
theorem smoothRepresentation_map_neg_one_eq_exp_pi_I_diagonal
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff IG 𝓘(ℝ, V →L[ℂ] V) ∞ R)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) :
    (R (Φ (-1)) : V →L[ℂ] V) =
      NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • LinearMap.toContinuousLinearMap
        ((smoothRepresentationLieHom R hR).comp φ sl2H)) := by
  have hcurve := congrFun (universalRankOneRotation_eq_map_sl2Rotation φ Φ hΦ hdΦ) Real.pi
  have hpi : Φ (-1) = universalRankOneHom φ (sl2UniversalRotation Real.pi) := by
    simpa only [sl2Rotation_pi] using hcurve.symm
  rw [hpi, smoothRepresentation_universalRotation_eq_exp R hR φ]
  let D := LinearMap.toContinuousLinearMap
    ((smoothRepresentationLieHom R hR).comp φ sl2CompactGenerator)
  have hsmul : (Real.pi : ℝ) • D = (Real.pi : ℂ) • D :=
    (IsScalarTower.algebraMap_smul ℂ Real.pi D).symm
  exact (congrArg NormedSpace.exp hsmul).trans
    (exp_pi_sl2_compactGenerator_eq_exp_pi_I_sl2H ((smoothRepresentationLieHom R hR).comp φ))

end Langlands.RealCoveringGroups
