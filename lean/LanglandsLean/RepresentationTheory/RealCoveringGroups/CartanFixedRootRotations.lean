import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-!
# Actual root rotations in the original Cartan-fixed subgroup

The home node is `unitary_shimura.root_rotation_fixed_subgroup`, in
`RepresentationTheory.RealCoveringGroups`. The source is the Cartan
intertwining following ABPTV (4.3), p. 710, and the exponential formula
(4.6), p. 711. These membership assertions are not separately numbered
in the paper.

The full differential of the smooth rank-one homomorphism identifies its
actual rotation with the existing group exponential. Cartan intertwining
then proves membership in the original fixed subgroup; the projection
identity proves membership of the actual covering lift in Ma's original
preimage subgroup. No membership assertion is an assumption.

## Conversion glossary

The fixed subgroup is the existing `cartanFixedSubgroup`, the equalizer of
the original automorphism and the identity. Covering preimages, matrix
rotations, tangent identifications and the exponential are the existing
objects. A normalized curve can be considered in the original total
cover; this does not supply a manifold structure on its fixed-subgroup
preimage or assert compactness of that subgroup. Membership in the smaller
subgroup M still requires the algebraic coroot comparison.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

/-- The full differential of the actual rank-one homomorphism identifies its rotation with the exponential of the normalized compact generator.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) (t : ℝ) :
    Φ (sl2Rotation t) = lieGroupExp (I := IG) (t • normalizedRootGenerator φ) := by
  rw [map_sl2Rotation_eq_lieGroupExp Φ hΦ t, hdΦ,
    sl2TangentLieEquiv.apply_symm_apply]
  rfl

/-- Cartan intertwining forces every actual rank-one rotation into the original fixed subgroup.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem map_sl2Rotation_mem_cartanFixedSubgroup
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ)
    (hθi : ContMDiff IG IG ∞ θ.symm)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X)) (t : ℝ) :
    Φ (sl2Rotation t) ∈ cartanFixedSubgroup θ := by
  have hZ : mulAutDifferential θ hθ hθi (normalizedRootGenerator φ) =
      normalizedRootGenerator φ := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ sl2CompactGenerator).symm
  rw [mem_cartanFixedSubgroup, map_sl2Rotation_eq_lieGroupExp_normalizedRootGenerator φ Φ hΦ hdΦ t]
  change θ.toMonoidHom (lieGroupExp (I := IG) (t • normalizedRootGenerator φ)) = _
  rw [lieGroupExp_naturality θ.toMonoidHom hθ]
  change lieGroupExp (I := IG)
    (mulAutDifferential θ hθ hθi (t • normalizedRootGenerator φ)) = _
  rw [map_smul, hZ]

end Langlands.RealCoveringGroups
