import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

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

local instance fixedRootMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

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

/-- The actual lifted rotation lies in Ma's original preimage of the Cartan-fixed subgroup.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem map_sl2RotationLift_mem_preimage_cartanFixedSubgroup
    {U E : Type*} [Group U] [TopologicalSpace U] [Group E]
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ)
    (hθi : ContMDiff IG IG ∞ θ.symm)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X))
    (F : U →* E) (hd : C.proj.comp F = Φ.comp q.proj) (t : ℝ) :
    F (sl2RotationLift q hq t) ∈ C.preimage (cartanFixedSubgroup θ) := by
  change C.proj (F (sl2RotationLift q hq t)) ∈ cartanFixedSubgroup θ
  have hp := DFunLike.congr_fun hd (sl2RotationLift q hq t)
  simp only [MonoidHom.comp_apply, sl2RotationLift_proj] at hp
  rw [hp]
  exact map_sl2Rotation_mem_cartanFixedSubgroup θ hθ hθi φ hτ Φ hΦ hdΦ t

omit [BoundarylessManifold IG G] [T2Space G] in
/-- A smooth one-parameter subgroup projecting to the actual integrated rotation satisfies the existing normalized-rotation predicate, with its actual projected tangent derivative.

Blueprint: unitary_shimura.root_rotation_fixed_subgroup
-/
theorem isNormalizedRootRotation_of_project_eq_map_sl2Rotation
    {EE HE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE}
    [Group E] [TopologicalSpace E] [ChartedSpace HE E]
    (i : E →* G)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X))
    (γ : ℝ → E) (hγ : ContMDiff 𝓘(ℝ, ℝ) IE ∞ γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hp : ∀ t : ℝ, i (γ t) = Φ (sl2Rotation t)) :
    IsNormalizedRootRotation (IG := IG) (IK := IE) i φ γ := by
  refine ⟨hγ, h0, hadd, ?_⟩
  have heq : (fun t ↦ i (γ t)) = fun t ↦ Φ (sl2Rotation t) := funext hp
  have hder : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 1)
      (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ Φ (sl2Rotation t)) 0 1) :=
    congrArg (fun f : ℝ → G ↦ (mfderiv 𝓘(ℝ, ℝ) IG f 0 1 : EG)) heq
  refine hder.trans ((mfderiv_map_sl2Rotation Φ hΦ).trans ?_)
  rw [hdΦ, sl2TangentLieEquiv.apply_symm_apply]
  rfl

end Langlands.RealCoveringGroups
