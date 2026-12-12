import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Normalized compact root rotations

A root rotation is an actual smooth one-parameter curve in the given compact
group. Its derivative, followed by the actual compact-group map, is the
normalized rank-one generator. In the covering application that compact map
is the original projection composed with the actual subgroup inclusion.

The compact tangent generator is the actual derivative at zero in the real
direction one. Its definition explicitly transports the basepoint by the
given equation `γ 0 = 1`. The prescribed root element is the actual value
`γ Real.pi`, regarded as an element of the existing inverse-image subgroup
through its supplied membership proof. No alternate element of its fibre is
chosen.

## Conversion glossary

`rootCompactGenerator` transports from `TangentSpace I (γ 0)` to
`TangentSpace I 1` along the explicit zero-value equation. Both tangent
spaces and their scalar structures are Mathlib's existing constructions.
The real direction `1` is in the usual tangent space of the real line.

The home node is `unitary_shimura.normalized_root_rotations`, in
`RepresentationTheory.RealCoveringGroups`. Existence and uniqueness of the
curves, integration of rank-one maps, and comparison with group exponentials
are separate assertions.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section CompactGenerator

variable {F H K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]

/-- The actual compact tangent generator of a curve based at the identity.
The basepoint identification is the given equation, not an additional vector.

Blueprint: unitary_shimura.normalized_root_rotations
-/
def rootCompactGenerator (γ : ℝ → K) (h0 : γ 0 = 1) : GroupLieAlgebra I K :=
  cast (congrArg (fun k : K ↦ TangentSpace I k) h0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))

/-- The tangent generator evaluates by the actual manifold derivative.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem rootCompactGenerator_eq_mfderiv (γ : ℝ → K) (h0 : γ 0 = 1) :
    rootCompactGenerator (I := I) γ h0 = mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) := by
  rfl

/-- Reversing the real parameter negates the actual tangent generator.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem rootCompactGenerator_reverse (γ : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1) :
    rootCompactGenerator (I := I) (fun t ↦ γ (-t)) (by simpa using h0) =
      -rootCompactGenerator (I := I) γ h0 := by
  rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv]
  have hn : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ -t) 0 =
      -(ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt).mfderiv
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (0 : ℝ)
    (show MDifferentiableAt 𝓘(ℝ, ℝ) I γ (-0) from
      hs.mdifferentiableAt (by simp))
    ((hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt.mdifferentiableAt)
  rw [hn] at hc
  rw [neg_zero] at hc
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ Neg.neg) 0 (1 : ℝ) =
    -(mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))
  rw [hc]
  let v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  change (mfderiv 𝓘(ℝ, ℝ) I γ 0) (-v) = -(mfderiv 𝓘(ℝ, ℝ) I γ 0 v)
  exact map_neg _ _

end CompactGenerator

section Normalization

variable {FK HK K FG HG G : Type*}
  [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ FK HK} [Group K] [TopologicalSpace K]
  [ChartedSpace HK K]
  [NormedAddCommGroup FG] [NormedSpace ℝ FG] [CompleteSpace FG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ FG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]

local instance instLieGroupRealMinSmoothnessOfNatWithTopENat_langlandsLean_3 : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.minSmoothness_le_infty

/-- A normalized root rotation is the actual smooth one-parameter curve
whose projected derivative is the specified normalized rank-one generator.
The normalization hypothesis on the rank-one homomorphism is retained by
the surrounding context.

Blueprint: unitary_shimura.normalized_root_rotations
-/
def IsNormalizedRootRotation (i : K →* G)
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (γ : ℝ → K) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) IK ∞ γ ∧ γ 0 = 1 ∧
    (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
    mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ) = normalizedRootGenerator φ

/-- The one-parameter subgroup law identifies the reversed parameter with
the actual inverse group element.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem IsNormalizedRootRotation.map_neg {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ) (t : ℝ) :
    γ (-t) = (γ t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hγ.2.2.1, neg_add_cancel, hγ.2.1]

/-- Reversing a normalized curve gives a smooth one-parameter subgroup.
Its projected generator is not asserted to equal the original generator.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem IsNormalizedRootRotation.reverse_one_parameter {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ) :
    ContMDiff 𝓘(ℝ, ℝ) IK ∞ (fun t ↦ γ (-t)) ∧
      (fun t ↦ γ (-t)) 0 = 1 ∧
      ∀ s t : ℝ, γ (-(s + t)) = γ (-s) * γ (-t) := by
  refine ⟨hγ.1.comp (contDiff_neg.contMDiff), ?_, ?_⟩
  · simpa using hγ.2.1
  · intro s t
    rw [neg_add, hγ.2.2.1]

/-- The actual derivative of the compact map sends the actual compact
generator to the normalized rank-one generator, by the manifold chain rule.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem IsNormalizedRootRotation.mfderiv_rootCompactGenerator {i : K →* G}
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → K} (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ)
    (hi : ContMDiff IK IG ∞ i) :
    mfderiv IK IG i (1 : K) (rootCompactGenerator (I := IK) γ hγ.2.1) =
      normalizedRootGenerator φ := by
  rw [rootCompactGenerator_eq_mfderiv]
  change @Eq (GroupLieAlgebra IG G)
    (mfderiv IK IG i (1 : K) (mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ)))
    (normalizedRootGenerator φ)
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := IK) (I'' := IG) (0 : ℝ)
    (hi.mdifferentiableAt (by simp)) (hγ.1.mdifferentiableAt (by simp))
  have hc' : (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ) :
      GroupLieAlgebra IG G) =
      mfderiv IK IG i (1 : K) (mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ)) := by
    let v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
    change (mfderiv 𝓘(ℝ, ℝ) IG (i ∘ γ) 0) v =
      (mfderiv IK IG i (1 : K)) ((mfderiv 𝓘(ℝ, ℝ) IK γ 0) v)
    rw [hc, hγ.2.1]
    rfl
  exact hc'.symm.trans hγ.2.2.2

end Normalization

section CoverElement

variable {G E : Type*} [Group G] [Group E]

/-- The prescribed root element is the actual value at pi, regarded as an
element of the original inverse-image subgroup through its membership proof.

Blueprint: unitary_shimura.normalized_root_rotations
-/
def rootCoverElement (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K M : Subgroup G)
    (γ : ℝ → C.preimage K) (hm : ((γ Real.pi) : E) ∈ C.preimage M) : C.preimage M :=
  ⟨((γ Real.pi) : E), hm⟩

/-- The prescribed root element is exactly the original curve value in the
original total covering group.

Blueprint: unitary_shimura.normalized_root_rotations
-/
@[simp] theorem rootCoverElement_coe (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (K M : Subgroup G) (γ : ℝ → C.preimage K)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    (rootCoverElement C K M γ hm : E) = ((γ Real.pi) : E) := rfl

/-- Reversal in the actual compact curve gives the inverse prescribed root
element in the same inverse-image subgroup.

Blueprint: unitary_shimura.normalized_root_rotations
-/
theorem rootCoverElement_reverse (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (K M : Subgroup G) (γ : ℝ → C.preimage K)
    (hneg : γ (-Real.pi) = (γ Real.pi)⁻¹)
    (hm : ((γ Real.pi) : E) ∈ C.preimage M) :
    rootCoverElement C K M (fun t ↦ γ (-t)) (by
      have heq : ((γ (-Real.pi)) : E) = (((γ Real.pi) : E))⁻¹ :=
        congrArg (fun k : C.preimage K ↦ (k : E)) hneg
      simpa only [heq] using (C.preimage M).inv_mem hm) =
      (rootCoverElement C K M γ hm)⁻¹ := by
  apply Subtype.ext
  exact congrArg (fun k : C.preimage K ↦ (k : E)) hneg

end CoverElement

end Langlands.RealCoveringGroups
