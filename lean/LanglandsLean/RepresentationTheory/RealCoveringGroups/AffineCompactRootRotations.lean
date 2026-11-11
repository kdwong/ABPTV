import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCartanRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Constructed root rotations in the original covering subgroup

The home node is `unitary_shimura.root_rotation_fixed_subgroup`, in
`RepresentationTheory.RealCoveringGroups`. The sources are the normalization
and integration following ABPTV (4.3), p. 710, and the actual exponential,
sign and period assertions following (4.6)--(4.7), p. 711, and the spectral
assertion before Remark 4.10, p. 712.

The original covering preimage has its prescribed finite-dimensional Lie
structure, and its actual projection is assumed smooth. Its required
differential range is proved from the original fixed-subgroup theorem.
The normalized root map, its integration, the covering lift and the smooth
curve in the original subgroup are constructed. The curve is identified
with that same covering lift, so its periods are derived rather than
assumed. No replacement subgroup, curve or period is introduced.

## Conversion glossary

All subgroups are the original subgroups with their inherited topologies.
The map into the original base group is the cover projection composed
with the existing subgroup inclusion. Exponential and derivative formulas
use the prescribed original subgroup atlas. Existence of that atlas and
its compatibility are hypotheses here; no new manifold structure or
compactness assertion is inferred. Algebraic Cartan and coroot comparison,
and endpoint membership in M, remain separate obligations.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineCompactRotationTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance affineCompactRotationT2Space : T2Space (points ℝ 𝔾 ℝ) := by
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

local instance affineCompactRotationMinSmoothness :
    LieGroup IG (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance affineCompactRotationTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ))]

local instance affineCompactRotationDerivedKilling :
    IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1) :=
  isKilling_derivedSeries

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG (points ℝ 𝔾 ℝ))]

local instance affineCompactRotationDerivedCartan :
    (a.comap (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

variable (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) E)
  (θ : MulAut (points ℝ 𝔾 ℝ))
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [FiniteDimensional ℝ EK] [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]

/-- Construct the normalized root homomorphism, its actual smooth integration and
covering lift, and its smooth normalized rotation in the original fixed-subgroup
preimage. The subgroup differential range, periods and sign uniqueness are conclusions.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem exists_ambient_cartan_compact_root_rotation_of_algebraicGroup
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) = -(h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C)
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (α : a.root) :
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
            ∃ γ : ℝ → C.preimage (cartanFixedSubgroup θ),
              IsNormalizedRootRotation (IG := IG) (IK := IK)
                (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) φ γ ∧
              (∀ t : ℝ, ((γ t) : E) =
                F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)) ∧
              (∀ t : ℝ, γ t = lieGroupExp (I := IK)
                (t • mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ))) ∧
              γ (4 * Real.pi) = 1 ∧
              ((γ Real.pi) : E) ^ 2 = F sl2DoubleCover.z ∧
              (IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
                sl2DoubleCover F ↔ ((γ Real.pi) : E) ^ 2 = C.z) ∧
              (¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
                sl2DoubleCover F ↔ γ (2 * Real.pi) = 1) ∧
              (∀ (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG (points ℝ 𝔾 ℝ))
                (δ : ℝ → C.preimage (cartanFixedSubgroup θ)),
                ψ ≠ 0 →
                ψ sl2E ∈ weightSpace (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ) →
                (∀ X, ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X)) →
                IsNormalizedRootRotation (IG := IG) (IK := IK)
                  (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) ψ δ →
                δ = γ ∨ δ = fun t ↦ γ (-t)) := by
  obtain ⟨β, hβ, φ, hφ, hH, hE, hτ, Φ, hΦ, hdΦ, F, hF, hd,
      _, _, _, _, _, h4, _, hsq, hmeta, hnmeta⟩ :=
    exists_ambient_cartan_root_rotation_of_algebraicGroup 𝔾 a θ hθ hθi hCartan ha α C hC
  let : Finite (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype).ker :=
    preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hRange := range_mfderiv_preimage_cartanFixedSubgroup
    (IG := IG) (IK := IK) θ C hθ hθi hC.1 hi
  have hZ : normalizedRootGenerator φ ∈ LinearMap.range (mfderiv IK IG
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)
      (1 : C.preimage (cartanFixedSubgroup θ))).toLinearMap := by
    rw [hRange]
    apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) _ _).mpr
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ sl2CompactGenerator).symm
  obtain ⟨γ, hγ, _⟩ := exists_unique_normalizedRootRotation_of_mem_range
    (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) hi φ hZ
  have heq := rootRotation_eq_sl2RotationLift_of_differential
    sl2DoubleCover sl2DoubleCover_isCoveringMap C hC.1 (cartanFixedSubgroup θ)
    φ γ hγ hi F hF.continuous Φ hΦ hd hdΦ
  refine ⟨β, hβ, φ, hφ, hH, hE, hτ, Φ, hΦ, hdΦ, F, hF, hd, γ, hγ,
    congrFun heq, oneParameter_eq_lieGroupExp hγ.1 hγ.2.1 hγ.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext ((congrFun heq (4 * Real.pi)).trans h4)
  · rw [congrFun heq Real.pi]
    exact hsq
  · rw [congrFun heq Real.pi]
    exact hmeta
  · refine hnmeta.trans ⟨?_, ?_⟩
    · intro h
      exact Subtype.ext ((congrFun heq (2 * Real.pi)).trans h)
    · intro h
      exact (congrFun heq (2 * Real.pi)).symm.trans
        (congrArg (fun x : C.preimage (cartanFixedSubgroup θ) ↦ (x : E)) h)
  · intro ψ δ hψ heψ hτψ hδ
    exact hγ.eq_or_reverse_of_generator_eq_or_eq_neg hδ hi
      (ambient_cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hθ hθi)
        ha α φ ψ hφ hψ hE heψ hτ hτψ)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The constructed root maps and actual smooth curve in the original covering
subgroup have half-integral imaginary differential eigenvalues in every given finite
complex representation, and integral eigenvalues when the constructed root map is
nonmetaplectic. No curve, integrating map or period is an input.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem exists_ambient_cartan_root_rotation_with_spectrum_of_algebraicGroup
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) = -(h : GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C)
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (α : a.root) :
    ∃ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG (points ℝ 𝔾 ℝ))
      (Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ)
      (F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
      (γ : ℝ → C.preimage (cartanFixedSubgroup θ)),
      φ ≠ 0 ∧
      φ sl2E ∈ weightSpace (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ) ∧
      (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ ∧
      (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧
      C.proj.comp F = Φ.comp sl2DoubleCover.proj ∧
      ∃ hγ : IsNormalizedRootRotation (IG := IG) (IK := IK)
          (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) φ γ,
        (∀ (hV : Module.Finite ℂ V) (ρ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
          (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (z : ℂ),
          (imaginaryFiniteRepresentationDifferential hV ρ hρ
            (rootCompactGenerator (I := IK) γ hγ.2.1)).HasEigenvalue z →
          ∃ n : ℤ, z = (n : ℂ) / 2) ∧
        (¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover F →
          ∀ (hV : Module.Finite ℂ V) (ρ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
            (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (z : ℂ),
            (imaginaryFiniteRepresentationDifferential hV ρ hρ
              (rootCompactGenerator (I := IK) γ hγ.2.1)).HasEigenvalue z →
            ∃ n : ℤ, z = (n : ℂ)) := by
  obtain ⟨_, _, φ, hφ, _, hE, hτ, Φ, hΦ, hdΦ, F, hF, hd, γ, hγ, _, _, h4,
      _, _, hnmeta, _⟩ :=
    exists_ambient_cartan_compact_root_rotation_of_algebraicGroup 𝔾 a C θ
      hθ hθi hCartan ha hC hi α
  refine ⟨φ, Φ, F, γ, hφ, hE, hτ, hΦ, hdΦ, hF, hd, hγ, ?_, ?_⟩
  · intro hV ρ hρ z hz
    exact four_pi_period_imaginary_eigenvalue hV ρ hρ γ hγ.1 hγ.2.1 hγ.2.2.1 h4 z hz
  · intro hn hV ρ hρ z hz
    exact two_pi_period_imaginary_eigenvalue hV ρ hρ γ hγ.1 hγ.2.1 hγ.2.2.1
      (hnmeta.mp hn) z hz

end Langlands.RealCoveringGroups
