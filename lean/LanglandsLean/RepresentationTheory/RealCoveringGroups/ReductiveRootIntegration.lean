import LanglandsLean.RepresentationTheory.RealCoveringGroups.UniversalRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration

/-!
# Universal integration of the constructed normalized root homomorphism

The home node is `unitary_shimura.rank_one_lie_integration`, in
`RepresentationTheory.RealCoveringGroups`. The source is the normalization
and integration discussion following ABPTV (4.3), p. 710.

The existing derived-Cartan normalization constructs the Lie homomorphism
in the actual tangent Lie algebra. Lie II then constructs its unique
smooth integration on the original universal covering group. Neither map
is assumed. The central-radical and derived-Cartan
hypotheses are retained explicitly; they are not deduced from the original
algebraic group by this result. No descent period or algebraic coroot
comparison is asserted.

## Conversion glossary

The coroot belongs to the existing actual derived ideal and is included in
the original tangent algebra. Its nondegenerate Killing form is supplied
by the proved derived-algebra theorem. The Cartan automorphism is the
actual group differential. The integration differential uses the already
proved `sl2UniversalTangentLieEquiv`, not a separately specified Lie action.
-/

noncomputable section
open LieAlgebra LieModule
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

local instance reductiveRootIntegrationLieGroupMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance reductiveRootIntegrationTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra I G)]

local instance reductiveRootIntegrationDerivedKilling :
    IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra I G) 1) :=
  isKilling_derivedSeries

variable (b : LieSubalgebra ℝ (derivedSeries ℝ (GroupLieAlgebra I G) 1))
  [b.IsCartanSubalgebra]
  [IsTriangularizable ℝ b (derivedSeries ℝ (GroupLieAlgebra I G) 1)]
  (θ : MulAut G)

/-- From the stated actual derived-Cartan hypotheses, construct both the
normalized rank-one Lie homomorphism and its unique smooth universal
integration, retaining the full actual differential identity.

Blueprint: unitary_shimura.rank_one_lie_integration
-/
theorem exists_derived_cartan_root_universalHom
    (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (hb : ∀ h : b, derivedLieEquiv (mulAutDifferential θ hθ hθi)
      (h : derivedSeries ℝ (GroupLieAlgebra I G) 1) =
        -(h : derivedSeries ℝ (GroupLieAlgebra I G) 1))
    (α : b.root) :
    ∃ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (F : Sl2UniversalCover →* G),
      φ ≠ 0 ∧
      φ sl2H = ((IsKilling.coroot α.1 : derivedSeries ℝ (GroupLieAlgebra I G) 1) :
        GroupLieAlgebra I G) ∧
      φ sl2E ∈ weightSpace (GroupLieAlgebra I G) (α.1 : b → ℝ) ∧
      (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F ∧
      (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F 1 X = φ (sl2UniversalTangentLieEquiv X)) ∧
      (∀ F' : Sl2UniversalCover →* G,
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ F' →
        (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) Sl2UniversalCover,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F' 1 X = φ (sl2UniversalTangentLieEquiv X)) →
        F' = F) := by
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_derived_cartan_root_sl2Hom b (mulAutDifferential θ hθ hθi) hCartan hb α
  exact ⟨φ, universalRankOneHom φ, hφ, hH, hE, hτ,
    contMDiff_universalRankOneHom φ, universalRankOneHom_mfderiv φ,
    universalRankOneHom_unique φ⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

local instance derivedLinearTargetComplete : CompleteSpace V :=
  FiniteDimensional.complete ℂ V

/-- Construct the normalized Lie homomorphism in the actual derived ideal
and its unique smooth integration on the original real SL2, under the
stated derived-Cartan hypotheses and a given faithful smooth representation.

Blueprint: unitary_shimura.linear_rank_one_integration
-/
theorem exists_derived_cartan_root_rankOneHom
    (R : G →* (V →L[ℂ] V)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ R) (hRi : Function.Injective R)
    (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (hb : ∀ h : b, derivedLieEquiv (mulAutDifferential θ hθ hθi)
      (h : derivedSeries ℝ (GroupLieAlgebra I G) 1) =
        -(h : derivedSeries ℝ (GroupLieAlgebra I G) 1))
    (α : b.root) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G,
      φ ≠ 0 ∧
      φ sl2H = ((IsKilling.coroot α.1 : derivedSeries ℝ (GroupLieAlgebra I G) 1) :
        GroupLieAlgebra I G) ∧
      φ sl2E ∈ weightSpace (GroupLieAlgebra I G) (α.1 : b → ℝ) ∧
      (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
      ∃! Φ : RealCoveringGroup.RealSL 2 →* G,
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X) := by
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_derived_cartan_root_sl2Hom b (mulAutDifferential θ hθ hθi) hCartan hb α
  exact ⟨φ, hφ, hH, hE, hτ, existsUnique_rankOneHom_of_faithful R hR hRi φ⟩

end Langlands.RealCoveringGroups
