import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCompactRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRadical

/-!
# Original-subgroup root rotations from the derived Cartan form

The home node is `unitary_shimura.root_rotation_fixed_subgroup`, in
`RepresentationTheory.RealCoveringGroups`. The sources are the normalization
following ABPTV (4.3), p. 710, and the rotation and spectrum discussion
following (4.6)--(4.7), pp. 711--712.

Positive definiteness of the existing twisted intrinsic Killing form on the
actual derived ideal supplies central solvable radical. Involutivity of the
actual smooth group automorphism gives involutivity of its actual Lie
algebra differential. The existing ambient-Cartan theorem then constructs
the normalized Lie map, its integration and covering lift, the original
subgroup-valued curve and its representation spectra. There is no separate
central-radical, semisimplicity, integrating-map or curve hypothesis.

## Conversion glossary

The algebraic group, real-point topology, tangent Lie algebra, Cartan
subalgebra and root, covering preimage, subgroup atlas and positive quadratic
form are the existing ones. Positivity is an explicit hypothesis on the
original derived Cartan form, not a newly defined predicate. The algebraic
Cartan, root and coroot comparisons remain separate assertions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance positiveCartanRotationTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance positiveCartanRotationT2Space : T2Space (points ℝ 𝔾 ℝ) := by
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

local instance positiveCartanRotationMinSmoothness :
    LieGroup IG (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance positiveCartanRotationTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG (points ℝ 𝔾 ℝ))]

variable (C : RealCoveringGroup.AlgebraicDoubleCover (points ℝ 𝔾 ℝ) E)
  (θ : MulAut (points ℝ 𝔾 ℝ))
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [FiniteDimensional ℝ EK] [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- Construct the original subgroup-valued normalized root rotation and its
integral or half-integral representation spectra from involutivity and positivity
of the actual derived Cartan form, deriving central radical within the proof.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem exists_ambient_cartan_root_rotation_with_spectrum_of_posDef_cartanForm
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hinv : Function.Involutive θ)
    (hpos : (cartanForm (derivedLieEquiv
      (mulAutDifferential θ hθ hθi))).toQuadraticMap.PosDef)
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
  have : HasCentralRadical ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ hθ hθi) hpos
  have : IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra IG (points ℝ 𝔾 ℝ)) 1) :=
    isKilling_derivedSeries
  have hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)) := by
    refine ⟨derivedLieEquiv_involutive (mulAutDifferential θ hθ hθi) ?_, hpos⟩
    intro X
    change @Eq EG (mfderiv IG IG θ 1 (mfderiv IG IG θ 1 X)) X
    exact mfderiv_one_involutive θ hθ hinv X
  exact exists_ambient_cartan_root_rotation_with_spectrum_of_algebraicGroup
    𝔾 a C θ hθ hθi hCartan ha hC hi α

end Langlands.RealCoveringGroups
