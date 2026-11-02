import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations

/-!
# Linear rank-one integration and the original central double cover

The home node is `unitary_shimura.affine_rank_one_integration`, in
`RepresentationTheory.RealCoveringGroups`. The source is the integration
paragraph following ABPTV (4.3), p. 710, followed by the rotation and
square assertions following (4.7), p. 711.

The base homomorphism is first constructed into the original algebraic
real-point group. Its smooth lift through the original Ma cover and
the actual rotations and periods are then constructed by the existing
covering theorem. No integrating map, lift, curve, or period is assumed.
The algebraic root and coroot comparisons are separate assertions.

## Conversion glossary

All carriers, topologies, group laws, tangent brackets and projections
are the original ones. `Sl2UniversalCover ⧸ sl2FourPiSubgroup` is the
existing connected double cover of Ma's original real SL2, with its
proved smooth structure. The curve is the actual image of its existing
identity-based lifted rotation in the original total covering group.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineRankOneCoverBaseTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance affineRankOneCoverBaseT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

local instance affineRankOneCoverBaseTopologicalGroup :
    IsTopologicalGroup (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_isTopologicalGroup (G := 𝔾)

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG (points ℝ 𝔾 ℝ)] [LieGroup IG ∞ (points ℝ 𝔾 ℝ)]
  {E EE HE : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [IE.Boundaryless]
  [ChartedSpace HE E] [LieGroup IE ∞ E]

local instance affineRankOneCoverLieGroupMinSmoothness :
    LieGroup IG (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- Construct the smooth map on the original linear group, its smooth map into the original central double cover, and the actual lifted rotation with its periods and metaplectic square alternatives, from the prescribed Lie homomorphism alone.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem exists_rankOneHom_and_smooth_cover_rotation_of_algebraicGroup
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆
      GroupLieAlgebra IG (points ℝ 𝔾 ℝ))
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) E)
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C) :
    ∃ Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ ∧
      (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) ∧
      ∃ F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧
        C.proj.comp F = Φ.comp sl2DoubleCover.proj ∧
        let γ := fun t : ℝ ↦ F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)
        ContMDiff 𝓘(ℝ, ℝ) IE ∞ γ ∧
        γ 0 = 1 ∧ (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
        (∀ t : ℝ, C.proj (γ t) = Φ (sl2Rotation t)) ∧
        γ (4 * Real.pi) = 1 ∧ γ (2 * Real.pi) = F sl2DoubleCover.z ∧
        (γ Real.pi) ^ 2 = F sl2DoubleCover.z ∧
        (IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
          sl2DoubleCover F ↔ (γ Real.pi) ^ 2 = C.z) ∧
        (¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
          sl2DoubleCover F ↔ γ (2 * Real.pi) = 1) := by
  obtain ⟨Φ, ⟨hΦ, hdΦ⟩, _⟩ := existsUnique_rankOneHom_of_algebraicGroup 𝔾 φ
  obtain ⟨F, hF, hd, hγ⟩ := exists_smooth_rankOneLift_with_rotation C hC Φ hΦ
  exact ⟨Φ, hΦ, hdΦ, F, hF, hd, hγ⟩

end Langlands.RealCoveringGroups
