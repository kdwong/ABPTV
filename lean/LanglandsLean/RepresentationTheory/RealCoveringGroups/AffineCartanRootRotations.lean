import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRootIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign

/-!
# Constructed rotations for roots of the original ambient Cartan

The home node is `unitary_shimura.root_rotation_fixed_subgroup`, in
`RepresentationTheory.RealCoveringGroups`. This combines the normalization
following ABPTV (4.3), p. 710, with the exponential (4.6) and period and
square assertions following (4.7), p. 711. It is a structural consequence
of those passages, not a separately numbered result of the paper.

Starting with the original ambient splitting Lie Cartan and its root,
construct the normalized Lie homomorphism, its smooth integration on
Ma's original SL2, its smooth lift through the original central cover,
and the actual covering rotation. Fixed-subgroup membership, the tangent
comparison, the exponential identity and the source periods are proved.
Neither a normalized homomorphism, an integrating map, a lifted curve,
fixed-subgroup membership nor a period is an assumption.

## Conversion glossary

The real points have their original regular-function topology and given
compatible Lie structure. Cartans and roots are the existing Lie objects.
The cover, projection and preimage subgroup are Ma's existing objects.
The curve is smooth in the original total covering group and lies in the
original preimage of the fixed subgroup. No Lie atlas on that subgroup
or compactness assertion is deduced from membership. The algebraic origin
of the Lie Cartan, the coroot comparison and membership in M remain
separate assertions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineCartanRotationTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance affineCartanRotationT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG (points ℝ 𝔾 ℝ)] [LieGroup IG ∞ (points ℝ 𝔾 ℝ)]
  {E EE HE : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [IE.Boundaryless]
  [ChartedSpace HE E] [LieGroup IE ∞ E]

local instance affineCartanRotationMinSmoothness :
    LieGroup IG (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance affineCartanRotationTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ))]

local instance affineCartanRotationDerivedKilling :
    IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1) :=
  isKilling_derivedSeries

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG (points ℝ 𝔾 ℝ))]

local instance affineCartanRotationDerivedCartan :
    (a.comap (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

/-- Construct normalized root maps and their actual covering rotations from the original
ambient splitting Cartan. The rotations lie in the original fixed-subgroup preimage,
have the actual lifted generator and exponential, and satisfy the source-cover periods.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem exists_ambient_cartan_root_rotation_of_algebraicGroup
    (θ : MulAut (points ℝ 𝔾 ℝ))
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) = -(h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
    (α : a.root)
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) E)
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C) :
    ∃ β : (a.comap (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1).incl).root,
      (∀ h : a.comap (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1).incl,
        β.1 h = α.1 ⟨h.1.1, h.2⟩) ∧
      ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG (points ℝ 𝔾 ℝ),
        φ ≠ 0 ∧
        φ sl2H = ((IsKilling.coroot β.1 :
          derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1) :
            GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) ∧
        φ sl2E ∈ weightSpace (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ) ∧
        (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
        ∃ Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ,
          ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ ∧
          (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) ∧
          ∃ F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
            ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧
            C.proj.comp F = Φ.comp sl2DoubleCover.proj ∧
            let γ := fun t : ℝ ↦ F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)
            IsNormalizedRootRotation (IG := IG) (IK := IE) C.proj φ γ ∧
            (∀ t : ℝ, C.proj (γ t) = Φ (sl2Rotation t)) ∧
            (∀ t : ℝ, γ t ∈ C.preimage (cartanFixedSubgroup θ)) ∧
            mfderiv IE IG C.proj (1 : E) (mfderiv 𝓘(ℝ, ℝ) IE γ 0 (1 : ℝ)) =
              normalizedRootGenerator φ ∧
            (∀ t : ℝ, γ t = lieGroupExp (I := IE) (t • mfderiv 𝓘(ℝ, ℝ) IE γ 0 (1 : ℝ))) ∧
            γ (4 * Real.pi) = 1 ∧ γ (2 * Real.pi) = F sl2DoubleCover.z ∧
            (γ Real.pi) ^ 2 = F sl2DoubleCover.z ∧
            (IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
              sl2DoubleCover F ↔ (γ Real.pi) ^ 2 = C.z) ∧
            (¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
              sl2DoubleCover F ↔ γ (2 * Real.pi) = 1) := by
  obtain ⟨β, hβ, φ, hφ, hH, hE, hτ, Φ, ⟨hΦ, hdΦ⟩, _⟩ :=
    exists_ambient_cartan_root_rankOneHom_of_algebraicGroup 𝔾 a θ hθ hθi hCartan ha α
  obtain ⟨F, hF, hd, hγs, hγ0, hγadd, hproj, h4, h2, hsq, hmeta, hnmeta⟩ :=
    exists_smooth_rankOneLift_with_rotation C hC Φ hΦ
  let γ := fun t : ℝ ↦ F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)
  have hγ : IsNormalizedRootRotation (IG := IG) (IK := IE) C.proj φ γ :=
    isNormalizedRootRotation_of_project_eq_map_sl2Rotation C.proj φ Φ hΦ hdΦ
      γ hγs hγ0 hγadd hproj
  refine ⟨β, hβ, φ, hφ, hH, hE, hτ, Φ, hΦ, hdΦ, F, hF, hd, hγ, hproj, ?_, ?_, ?_,
    h4, h2, hsq, hmeta, hnmeta⟩
  · intro t
    exact map_sl2RotationLift_mem_preimage_cartanFixedSubgroup
      sl2DoubleCover sl2DoubleCover_isCoveringMap C θ hθ hθi φ hτ Φ hΦ hdΦ F hd t
  · exact hγ.mfderiv_rootCompactGenerator hC.2
  · exact oneParameter_eq_lieGroupExp hγs hγ0 hγadd

omit [IsTopologicalGroup E] in
/-- The original ambient-root sign alternatives give equality or parameter reversal
of normalized curves in the original total cover, and equality or inversion of their
actual endpoints. No compact-subgroup manifold structure is assumed.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem ambient_cartan_root_rotation_eq_or_reverse_of_algebraicGroup
    (θ : MulAut (points ℝ 𝔾 ℝ))
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) = -(h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
    (α : a.root)
    (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) E)
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C)
    (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG (points ℝ 𝔾 ℝ))
    (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (heφ : φ sl2E ∈ weightSpace (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ))
    (heψ : ψ sl2E ∈ weightSpace (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X))
    (γ δ : ℝ → E)
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IE) C.proj φ γ)
    (hδ : IsNormalizedRootRotation (IG := IG) (IK := IE) C.proj ψ δ) :
    (δ = γ ∧ δ Real.pi = γ Real.pi) ∨
      (δ = (fun t ↦ γ (-t)) ∧ δ Real.pi = (γ Real.pi)⁻¹) := by
  let : Finite C.proj.ker := proj_ker_finite C
  have hgen := ambient_cartan_root_generator_eq_or_eq_neg a
    (mulAutDifferential θ hθ hθi) ha α φ ψ hφ hψ heφ heψ hτφ hτψ
  rcases hγ.eq_or_reverse_of_generator_eq_or_eq_neg hδ hC.2 hgen with heq | heq
  · exact Or.inl ⟨heq, congrFun heq Real.pi⟩
  · exact Or.inr ⟨heq, (congrFun heq Real.pi).trans (hγ.map_neg Real.pi)⟩

end Langlands.RealCoveringGroups
