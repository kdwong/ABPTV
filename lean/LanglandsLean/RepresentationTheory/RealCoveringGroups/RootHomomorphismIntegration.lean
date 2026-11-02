import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IntegratedRootRotationPeriods

/-!
# Root rotations under actual smooth rank-one homomorphisms

The home node is `unitary_shimura.integrated_root_rotation_periods`, in
`RepresentationTheory.RealCoveringGroups`. These comparisons supply the
differential and exponential identifications used in ABPTV (4.6)--(4.7),
p. 711. They are auxiliary implications, not a separately numbered theorem
of ABPTV and not an existence theorem for integrated homomorphisms.

The given smooth homomorphism has source Ma's original matrix `RealSL 2`.
The chain rule and the proved `sl2TangentLieEquiv` identify the derivative
of its literal rotation. Uniqueness of actual smooth one-parameter
subgroups then compares this rotation with the existing normalized compact
curve. The derivative comparison required by the covering theorem is
derived from the full differential identity of the given homomorphism.
No period, endpoint membership, or equality of entire curves is assumed.

## Conversion glossary

`sl2TangentLieEquiv` is the actual matrix-inclusion differential, identifying
the original tangent Lie algebra with Mathlib's existing trace-zero
matrices. Its inverse takes the standard matrix generator to the actual
rotation tangent vector. Target tangent fibres are the existing manifold
tangent fibres; model-space-typed equalities express their identifications
at the equal basepoints `sl2Rotation 0 = 1` and `f 1 = 1`. The projection
of the compact curve is the existing `C.proj.comp (C.preimage K).subtype`.

Existence of the homomorphisms, the comparison with an algebraic coroot at
minus one, and existence of a connected source cover are not asserted.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

local instance rootIntegrationSl2LieGroupMinSmoothness : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) (minSmoothness ℝ 3)
    (RealCoveringGroup.RealSL 2) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

omit [LieGroup I ∞ G] in
/-- The actual derivative of the image of the literal matrix rotation is the differential of the given homomorphism applied to the actual tangent corresponding to the standard compact generator.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem mfderiv_map_sl2Rotation (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ f (sl2Rotation t)) 0 1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1
        (sl2TangentLieEquiv.symm sl2CompactGenerator) := by
  have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Rotation 0 1 =
      sl2TangentLieEquiv.symm sl2CompactGenerator := by
    apply sl2TangentLieEquiv.injective
    exact sl2TangentLinearEquiv_rotation_generator.trans
      (sl2TangentLieEquiv.apply_symm_apply _).symm
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := I) (f := sl2Rotation) (g := f) 0
    (hf.mdifferentiableAt (by simp))
    (contMDiff_sl2Rotation.mdifferentiableAt (by simp)) 1
  change @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ f (sl2Rotation t)) 0 1)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f (sl2Rotation 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Rotation 0 1)) at hc
  rw [hgen] at hc
  have hb : @Eq E
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f (sl2Rotation 0)
        (sl2TangentLieEquiv.symm sl2CompactGenerator))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1
        (sl2TangentLieEquiv.symm sl2CompactGenerator)) :=
    congrArg (fun g : RealCoveringGroup.RealSL 2 ↦
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f g
        (sl2TangentLieEquiv.symm sl2CompactGenerator) : E)) sl2Rotation_zero
  exact hc.trans hb

variable [CompleteSpace E] [BoundarylessManifold I G] [T2Space G]

/-- The image of the literal matrix rotation under a given smooth homomorphism is the exponential of its actual infinitesimal generator.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem map_sl2Rotation_eq_lieGroupExp (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f) (t : ℝ) :
    f (sl2Rotation t) = lieGroupExp (I := I)
      (t • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1
        (sl2TangentLieEquiv.symm sl2CompactGenerator)) := by
  have h := oneParameter_eq_lieGroupExp (hf.comp contMDiff_sl2Rotation)
    (by simp only [Function.comp_apply, sl2Rotation_zero, map_one])
    (by intro s t; simp only [Function.comp_apply, sl2Rotation_add, map_mul]) t
  change f (sl2Rotation t) = lieGroupExp (I := I)
    (t • mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ f (sl2Rotation t)) 0 1) at h
  rw [mfderiv_map_sl2Rotation f hf] at h
  exact h

/-- The image of minus the identity is the exponential at pi of the actual infinitesimal compact generator.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem map_neg_one_eq_lieGroupExp (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f) :
    f (-1) = lieGroupExp (I := I)
      (Real.pi • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1
        (sl2TangentLieEquiv.symm sl2CompactGenerator)) := by
  simpa only [sl2Rotation_pi] using map_sl2Rotation_eq_lieGroupExp f hf Real.pi

/-- The actual infinitesimal generator of a smooth homomorphism from the linear special-linear group has the proved two-pi exponential period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem lieGroupExp_two_pi_sl2_generator (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f) :
    lieGroupExp (I := I) (G := G)
      ((2 * Real.pi) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1
        (sl2TangentLieEquiv.symm sl2CompactGenerator)) = 1 := by
  rw [← map_sl2Rotation_eq_lieGroupExp f hf, sl2Rotation_two_pi, map_one]

local instance rootIntegrationTargetLieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

section Normalized

variable {FK HK K : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ FK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]

omit [BoundarylessManifold I G] [T2Space G] in
/-- The full differential identity of a given integrated homomorphism implies the actual derivative comparison with the normalized compact curve.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem IsNormalizedRootRotation.mfderiv_eq_map_sl2Rotation
    {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = φ (sl2TangentLieEquiv X)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ i (γ t)) 0 1 =
      mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ f (sl2Rotation t)) 0 1 := by
  rw [mfderiv_map_sl2Rotation f hf, hdf, sl2TangentLieEquiv.apply_symm_apply]
  exact hγ.2.2.2

/-- The projected normalized compact curve equals the image of the literal matrix rotation, by actual one-parameter subgroup uniqueness and the differential identity.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem IsNormalizedRootRotation.project_eq_map_sl2Rotation
    {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (hi : ContMDiff IK I ∞ i)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = φ (sl2TangentLieEquiv X)) :
    (fun t ↦ i (γ t)) = fun t ↦ f (sl2Rotation t) := by
  apply smooth_oneParameter_eq_of_mfderiv_eq (hi.comp hγ.1) (hf.comp contMDiff_sl2Rotation)
  · simp only [Function.comp_apply, hγ.2.1, map_one]
  · simp only [Function.comp_apply, sl2Rotation_zero, map_one]
  · intro s t
    simp only [Function.comp_apply, hγ.2.2.1, map_mul]
  · intro s t
    simp only [Function.comp_apply, sl2Rotation_add, map_mul]
  · exact hγ.mfderiv_eq_map_sl2Rotation f hf hdf

/-- The projected endpoint of a normalized compact curve is the image of minus the identity under the given integrated homomorphism.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem IsNormalizedRootRotation.project_pi_eq_map_neg_one
    {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := I) (IK := IK) i φ γ)
    (hi : ContMDiff IK I ∞ i)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = φ (sl2TangentLieEquiv X)) :
    i (γ Real.pi) = f (-1) := by
  simpa only [sl2Rotation_pi] using
    congrFun (hγ.project_eq_map_sl2Rotation hi f hf hdf) Real.pi

end Normalized

section Cover

variable {U V FK HK : Type*} [Group U] [TopologicalSpace U]
  [Group V] [TopologicalSpace V]
  [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ FK HK}

/-- The normalized compact curve equals the image of the constructed source lift; the curve derivative comparison is proved from the full differential identity of the given rank-one homomorphism.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem rootRotation_eq_sl2RotationLift_of_differential
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2))
    (C : RealCoveringGroup.AlgebraicDoubleCover G V)
    (hp : IsCoveringMap (C.proj : V → G))
    (K : Subgroup G) [ChartedSpace HK (C.preimage K)]
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (γ : ℝ → C.preimage K)
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hi : ContMDiff IK I ∞ (C.proj.comp (C.preimage K).subtype))
    (F : U →* V) (hF : Continuous F) (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hd : C.proj.comp F = f.comp q.proj)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = φ (sl2TangentLieEquiv X)) :
    (fun t : ℝ ↦ ((γ t) : V)) = fun t ↦ F (sl2RotationLift q hq t) := by
  exact rootRotation_eq_sl2RotationLift q hq C hp K γ hγ.1.continuous hγ.2.1
    hγ.2.2.1 F hF f hd (hi.comp hγ.1) (hf.comp contMDiff_sl2Rotation)
    (hγ.mfderiv_eq_map_sl2Rotation f hf hdf)

omit [Group U] [TopologicalSpace U] in
/-- Membership of the prescribed compact endpoint in the inverse image of a subgroup is equivalent to membership of the image of minus the identity. No endpoint membership is assumed.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem normalizedRootRotation_pi_mem_preimage_iff
    (C : RealCoveringGroup.AlgebraicDoubleCover G V)
    (K M : Subgroup G) [ChartedSpace HK (C.preimage K)]
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
    (γ : ℝ → C.preimage K)
    (hγ : IsNormalizedRootRotation (IG := I) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hi : ContMDiff IK I ∞ (C.proj.comp (C.preimage K).subtype))
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I f 1 X = φ (sl2TangentLieEquiv X)) :
    ((γ Real.pi) : V) ∈ C.preimage M ↔ f (-1) ∈ M := by
  change C.proj ((γ Real.pi) : V) ∈ M ↔ f (-1) ∈ M
  have hp := hγ.project_pi_eq_map_neg_one hi f hf hdf
  change C.proj ((γ Real.pi) : V) = f (-1) at hp
  rw [hp]

end Cover

end Langlands.RealCoveringGroups
