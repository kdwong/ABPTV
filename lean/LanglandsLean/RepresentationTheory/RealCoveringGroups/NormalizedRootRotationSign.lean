import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization

/-!
# Sign changes of actual normalized compact rotations

The home node is `unitary_shimura.normalized_root_rotation_sign`, in
`RepresentationTheory.RealCoveringGroups`.

ABPTV states sign ambiguity after (4.3), p. 710, and inversion of the
prescribed endpoint after (4.6), p. 711. The intermediate comparison of
the entire actual curves follows from injectivity of the actual compact
differential and the proved uniqueness of smooth one-parameter subgroups.

## Conversion glossary

The curves and Lie homomorphisms are the existing normalized objects.
`rootCompactGenerator` is their actual tangent derivative, with its given
identity basepoint. Subgroup coercions in the last theorem are the original
inclusions into the given covering group. No new tangent, curve, or endpoint
is introduced, and no period or integration assertion is assumed proved.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section Curves

variable {EC HC C EG HG G : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [LieGroup IC ∞ C]
  [BoundarylessManifold IC C] [T2Space C]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]

local instance rootRotationSignLieGroupSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- Equal projected normalized generators give equality of the actual compact curves.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem IsNormalizedRootRotation.eq_of_generator_eq
    {i : C →* G} [Finite i.ker]
    {φ ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ δ : ℝ → C}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ)
    (hδ : IsNormalizedRootRotation (IG := IG) (IK := IC) i ψ δ)
    (hi : ContMDiff IC IG ∞ i)
    (hgen : normalizedRootGenerator ψ = normalizedRootGenerator φ) : δ = γ := by
  have hactual : rootCompactGenerator (I := IC) δ hδ.2.1 =
      rootCompactGenerator (I := IC) γ hγ.2.1 :=
    (injective_mfderiv_of_finite_ker (I := IC) (J := IG) i hi)
      ((hδ.mfderiv_rootCompactGenerator hi).trans
        (hgen.trans (hγ.mfderiv_rootCompactGenerator hi).symm))
  apply smooth_oneParameter_eq_of_mfderiv_eq hδ.1 hγ.1 hδ.2.1 hγ.2.1
    hδ.2.2.1 hγ.2.2.1
  change @Eq EC (mfderiv 𝓘(ℝ, ℝ) IC δ 0 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) IC γ 0 (1 : ℝ))
  exact hactual

omit [CompleteSpace EC] [LieGroup IC ∞ C] [BoundarylessManifold IC C] [T2Space C]
  [BoundarylessManifold IG G] [T2Space G] in
/-- Reversing the actual parameter realizes the opposite projected generator.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem IsNormalizedRootRotation.reverse_of_generator_eq_neg
    {i : C →* G}
    {φ ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → C}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ)
    (hi : ContMDiff IC IG ∞ i)
    (hgen : normalizedRootGenerator ψ = -normalizedRootGenerator φ) :
    IsNormalizedRootRotation (IG := IG) (IK := IC) i ψ (fun t ↦ γ (-t)) := by
  obtain ⟨hs, h0, hm⟩ := hγ.reverse_one_parameter
  refine ⟨hs, h0, hm, ?_⟩
  have hr := rootCompactGenerator_reverse (I := IG) (fun t ↦ i (γ t))
    (hi.comp hγ.1) (by simp only [hγ.2.1, map_one])
  simp only [rootCompactGenerator_eq_mfderiv] at hr
  change @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ (-t))) 0 (1 : ℝ))
    (normalizedRootGenerator (L := GroupLieAlgebra IG G) ψ)
  have hr' : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ (-t))) 0 (1 : ℝ))
      (-(mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ))) := hr
  have hd : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG (fun t ↦ i (γ t)) 0 (1 : ℝ))
      (normalizedRootGenerator (L := GroupLieAlgebra IG G) φ) := hγ.2.2.2
  have hz : @Eq EG (-(normalizedRootGenerator (L := GroupLieAlgebra IG G) φ))
      (normalizedRootGenerator (L := GroupLieAlgebra IG G) ψ) := hgen.symm
  exact hr'.trans ((congrArg (fun X : EG ↦ -X) hd).trans hz)

/-- The sign alternatives for actual projected generators give equality or
parameter reversal of the entire actual compact curves.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem IsNormalizedRootRotation.eq_or_reverse_of_generator_eq_or_eq_neg
    {i : C →* G} [Finite i.ker]
    {φ ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ δ : ℝ → C}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ)
    (hδ : IsNormalizedRootRotation (IG := IG) (IK := IC) i ψ δ)
    (hi : ContMDiff IC IG ∞ i)
    (hgen : normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ) :
    δ = γ ∨ δ = fun t ↦ γ (-t) := by
  rcases hgen with hgen | hgen
  · exact Or.inl (hγ.eq_of_generator_eq hδ hi hgen)
  · exact Or.inr ((hγ.reverse_of_generator_eq_neg hi hgen).eq_of_generator_eq hδ hi rfl)

local instance rootRotationSignTangentFiniteDimensional [FiniteDimensional ℝ EG] :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- Two normalized root homomorphisms for the same root in the stated
semisimple splitting setting give equal or parameter-reversed actual rotations.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem normalizedRootRotation_eq_or_reverse [FiniteDimensional ℝ EG] [CompactSpace C]
    [LieAlgebra.IsKilling ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (i : C →* G) [Finite i.ker] (θ : MulAut G)
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {α : a.root}
    {φ ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IC) a i θ hθ hθi α φ)
    (hψ : IsNormalizedRootHom (IG := IG) (IC := IC) a i θ hθ hθi α ψ)
    {γ δ : ℝ → C}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IC) i φ γ)
    (hδ : IsNormalizedRootRotation (IG := IG) (IK := IC) i ψ δ) :
    δ = γ ∨ δ = fun t ↦ γ (-t) :=
  hγ.eq_or_reverse_of_generator_eq_or_eq_neg hδ hφ.1
    (normalizedRootGenerator_eq_or_eq_neg a i θ hθ hθi ha hφ hψ)

end Curves

/-- Equality or parameter reversal of the original curves gives equality or
inversion of their prescribed endpoints in the original inverse-image subgroup.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem rootCoverElement_eq_or_inv_of_eq_or_reverse
    {G E : Type*} [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K M : Subgroup G)
    (γ δ : ℝ → C.preimage K)
    (hneg : ∀ t : ℝ, γ (-t) = (γ t)⁻¹)
    (hγ : ((γ Real.pi) : E) ∈ C.preimage M)
    (hδ : ((δ Real.pi) : E) ∈ C.preimage M)
    (hcurve : δ = γ ∨ δ = fun t ↦ γ (-t)) :
    rootCoverElement C K M δ hδ = rootCoverElement C K M γ hγ ∨
      rootCoverElement C K M δ hδ = (rootCoverElement C K M γ hγ)⁻¹ := by
  rcases hcurve with hcurve | hcurve
  · left
    apply Subtype.ext
    exact congrArg (fun c : C.preimage K ↦ (c : E)) (congrFun hcurve Real.pi)
  · right
    apply Subtype.ext
    change ((δ Real.pi) : E) = (((γ Real.pi) : E))⁻¹
    exact congrArg (fun c : C.preimage K ↦ (c : E))
      ((congrFun hcurve Real.pi).trans (hneg Real.pi))

end Langlands.RealCoveringGroups
