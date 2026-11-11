import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection

/-!
# Constructed normalized root maps on the original algebraic real points

The home node is `unitary_shimura.affine_rank_one_integration`, in
`RepresentationTheory.RealCoveringGroups`. This is the normalized-root
application of the integration paragraph following ABPTV (4.3), p. 710.

The normalized Lie homomorphism and the smooth homomorphism on the original
real SL2 are both constructed. No faithful representation, normalized map,
period, or ideal-complement hypothesis is supplied. The central-radical and
specified derived-Cartan hypotheses remain explicit.

## Conversion glossary

The group is the original `points ℝ G ℝ` with `realPointsTopology G` and its
given compatible finite-dimensional boundaryless real Lie structure. The
Cartan is a subalgebra of the actual derived ideal of its actual tangent
Lie algebra. Its canonical coroot and eigenspace use the original
inclusions. The automorphism on this algebra is the actual differential
of the original smooth group automorphism. The source is Ma's original
matrix SL2 with the already proved tangent Lie equivalence.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineRootIntegrationTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance affineRootIntegrationT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H (points ℝ 𝔾 ℝ)] [LieGroup I ∞ (points ℝ 𝔾 ℝ)]

local instance affineRootIntegrationLieGroupMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance affineRootIntegrationTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) := by
  change FiniteDimensional ℝ E
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ))]

local instance affineRootIntegrationDerivedKilling :
    IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) :=
  isKilling_derivedSeries

section AmbientCartan

variable (a : LieSubalgebra ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)))
  [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra I (points ℝ 𝔾 ℝ))]

local instance affineAmbientDerivedCartan :
    (a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

local instance affineAmbientDerivedTriangularizable :
    IsTriangularizable ℝ (a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl)
      (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) :=
  Langlands.RootData.isTriangularizable_comap_ideal a _

/-- Construct the normalized Lie homomorphism and its unique smooth integration on the
original real SL2 for a root of the original ambient Cartan. The derived Cartan and
its nonzero root are constructed by intersection and restriction.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem exists_ambient_cartan_root_rankOneHom_of_algebraicGroup
    (θ : MulAut (points ℝ 𝔾 ℝ))
    (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra I (points ℝ 𝔾 ℝ)) =
      -(h : GroupLieAlgebra I (points ℝ 𝔾 ℝ))) (α : a.root) :
    ∃ β : (a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl).root,
      (∀ h : a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl,
        β.1 h = α.1 ⟨h.1.1, h.2⟩) ∧
      ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (points ℝ 𝔾 ℝ),
        φ ≠ 0 ∧
        φ sl2H = ((IsKilling.coroot β.1 :
          derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) :
            GroupLieAlgebra I (points ℝ 𝔾 ℝ)) ∧
        φ sl2E ∈ weightSpace (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) (α.1 : a → ℝ) ∧
        (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
        ∃! Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ,
          ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
          ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X) := by
  obtain ⟨β, hβ, φ, hφ, hH, hE, hτ⟩ :=
    exists_ambient_cartan_root_sl2Hom a (mulAutDifferential θ hθ hθi) hCartan ha α
  exact ⟨β, hβ, φ, hφ, hH, hE, hτ, existsUnique_rankOneHom_of_algebraicGroup 𝔾 φ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The normalized quarter rotation on the original algebraic real points
induces the reflection of the ambient Cartan in its given Lie root. -/
theorem exists_ambient_cartan_root_reflection_of_algebraicGroup
    (θ : MulAut (points ℝ 𝔾 ℝ))
    (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra I (points ℝ 𝔾 ℝ)) =
      -(h : GroupLieAlgebra I (points ℝ 𝔾 ℝ))) (α : a.root) :
    ∃ β : (a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl).root,
      (∀ h : a.comap (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1).incl,
        β.1 h = α.1 ⟨h.1.1, h.2⟩) ∧
      ∃ n : points ℝ 𝔾 ℝ, ∀ x : a,
        LieGroups.lieAdjoint (I := I) n x = (x : GroupLieAlgebra I (points ℝ 𝔾 ℝ)) -
          α.1 x • ((IsKilling.coroot β.1 : derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) :
            GroupLieAlgebra I (points ℝ 𝔾 ℝ)) := by
  obtain ⟨β, hβ, φ, _, hH, hE, hτ, Φ, ⟨hΦ, hd⟩, _⟩ :=
    exists_ambient_cartan_root_rankOneHom_of_algebraicGroup 𝔾 a θ hθ hθi hCartan ha α
  obtain ⟨m, ρ, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation 𝔾
  let R := complexRepresentationOfRealMatrices ρ
  have hR : ContMDiff I 𝓘(ℝ, (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R (continuous_complexRepresentationOfRealMatrices ρ hρc)
  let Hβ := IsKilling.coroot β.1
  have hHa : φ sl2H ∈ a := by
    rw [hH]
    exact Hβ.property
  have hαH : (α.1 : a →ₗ[ℝ] ℝ) ⟨φ sl2H, hHa⟩ = 2 := by
    have he : (⟨φ sl2H, hHa⟩ : a) = ⟨Hβ.1.1, Hβ.2⟩ := Subtype.ext hH
    rw [he, Weight.toLinear_apply, ← hβ Hβ]
    exact IsKilling.root_apply_coroot ((a.comap _).isNonZero_coe_root β)
  refine ⟨β, hβ, Φ (sl2Rotation (Real.pi / 2)), fun x ↦ ?_⟩
  rw [← hH]
  exact rankOne_quarter_lieAdjoint_cartan_of_faithful R hR
    (injective_complexRepresentationOfRealMatrices ρ hρi) a (α.1 : a →ₗ[ℝ] ℝ)
    (mulAutDifferential θ hθ hθi) ha φ hHa hαH
    (fun y ↦ (mem_weightSpace (M := GroupLieAlgebra I (points ℝ 𝔾 ℝ)) _ _).mp hE y)
    hτ Φ hΦ hd x

end AmbientCartan

variable (b : LieSubalgebra ℝ (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1))
  [b.IsCartanSubalgebra]
  [IsTriangularizable ℝ b (derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1)]
  (θ : MulAut (points ℝ 𝔾 ℝ))

/-- Construct the nonzero normalized Lie homomorphism and its unique smooth integration on the original real SL2 into the original algebraic real-point group, under the explicit actual derived-Cartan hypotheses and central radical alone.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem exists_derived_cartan_root_rankOneHom_of_algebraicGroup
    (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (hb : ∀ h : b, derivedLieEquiv (mulAutDifferential θ hθ hθi)
      (h : derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) =
        -(h : derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1))
    (α : b.root) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (points ℝ 𝔾 ℝ),
      φ ≠ 0 ∧
      φ sl2H = ((IsKilling.coroot α.1 : derivedSeries ℝ (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) 1) :
        GroupLieAlgebra I (points ℝ 𝔾 ℝ)) ∧
      φ sl2E ∈ weightSpace (GroupLieAlgebra I (points ℝ 𝔾 ℝ)) (α.1 : b → ℝ) ∧
      (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
      ∃! Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ,
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X) := by
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_derived_cartan_root_sl2Hom b (mulAutDifferential θ hθ hθi) hCartan hb α
  exact ⟨φ, hφ, hH, hE, hτ, existsUnique_rankOneHom_of_algebraicGroup 𝔾 φ⟩

end Langlands.RealCoveringGroups
