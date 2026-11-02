import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential

/-!
# Root rotations in the original covered Cartan fixed subgroup

The home node is `unitary_shimura.normalized_root_rotation_sign`, in
`RepresentationTheory.RealCoveringGroups`. The source is the normalization
and sign discussion following ABPTV (4.3), p. 710, and the exponential and
inversion assertions following (4.6), p. 711.

Both the normalized Lie homomorphism and its actual smooth rotation are
constructed. The ambient algebra may have a nonzero center: central radical
gives nondegeneracy on its actual derived ideal. The
Cartan subalgebra and root belong to that original ideal, and the automorphism
is the restriction of the actual group differential. Their identification
with the Cartan and roots of the algebraic group remains a separate assertion.

The curve takes values in the original inverse image of the fixed subgroup,
with its inherited topology and supplied finite-dimensional Lie structure.
The range of its actual projection differential is proved by the fixed-subgroup
range theorem, not assumed. No rank-one group map, curve, period, or endpoint
membership in the inverse image of M is an assumption or a conclusion here.

## Conversion glossary

All tangent Lie brackets, derived ideals, eigenspaces, coroots and exponentials
are the existing constructions. The ambient root eigenspace uses the original
inclusions of the derived Cartan into the derived ideal and ambient algebra.
The subgroup map is exactly the original cover projection composed with
the inverse-image subgroup inclusion; no substitute subgroup is introduced.
-/

noncomputable section
open LieAlgebra LieModule
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local instance reductiveRootRotationTargetLieGroupMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
local instance reductiveRootRotationTangentFiniteDimensional : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra IG G)]

local instance reductiveRootRotationDerivedKilling :
    IsKilling ℝ (derivedSeries ℝ (GroupLieAlgebra IG G) 1) :=
  isKilling_derivedSeries

variable (b : LieSubalgebra ℝ (derivedSeries ℝ (GroupLieAlgebra IG G) 1))
  [b.IsCartanSubalgebra]
  [IsTriangularizable ℝ b (derivedSeries ℝ (GroupLieAlgebra IG G) 1)]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (θ : MulAut G)
  [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]

/-- Construct both the normalized homomorphism and the actual root rotation
from derived-Cartan hypotheses and the original covered fixed subgroup. The
ambient center is allowed, the actual differential range is proved, and every
other normalized choice gives the same curve or its parameter reversal.

Blueprint: unitary_shimura.normalized_root_rotation_sign
-/
theorem exists_reductiveRootRotation_with_sign_uniqueness
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (hb : ∀ h : b, derivedLieEquiv (mulAutDifferential θ hθ hθi)
      (h : derivedSeries ℝ (GroupLieAlgebra IG G) 1) = -(h : derivedSeries ℝ (GroupLieAlgebra IG G) 1))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (hC : IsCoveringMap (C.proj : E → G))
    (α : b.root) :
    ∃ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
      (γ : ℝ → C.preimage (cartanFixedSubgroup θ)),
      φ ≠ 0 ∧
      φ sl2H = ((IsKilling.coroot α.1 : derivedSeries ℝ (GroupLieAlgebra IG G) 1) : GroupLieAlgebra IG G) ∧
      φ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : b → ℝ) ∧
      (∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X)) ∧
      IsNormalizedRootRotation (IG := IG) (IK := IK)
        (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) φ γ ∧
      (∀ δ : ℝ → C.preimage (cartanFixedSubgroup θ),
        IsNormalizedRootRotation (IG := IG) (IK := IK)
          (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) φ δ → δ = γ) ∧
      (∀ t : ℝ, γ t = lieGroupExp (I := IK)
        (t • mfderiv 𝓘(ℝ, ℝ) IK γ 0 (1 : ℝ))) ∧
      (∀ (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
        (δ : ℝ → C.preimage (cartanFixedSubgroup θ)),
        ψ ≠ 0 → ψ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : b → ℝ) →
        (∀ X, ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X)) →
        IsNormalizedRootRotation (IG := IG) (IK := IK)
          (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) ψ δ →
        (δ = γ ∨ δ = fun t ↦ γ (-t)) ∧
        (δ Real.pi = γ Real.pi ∨ δ Real.pi = (γ Real.pi)⁻¹)) := by
  let : Finite (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype).ker :=
    preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hRange := range_mfderiv_preimage_cartanFixedSubgroup
    (IG := IG) (IK := IK) θ C hθ hθi hC hi
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_derived_cartan_root_sl2Hom b (mulAutDifferential θ hθ hθi) hCartan hb α
  have hZ : normalizedRootGenerator φ ∈ LinearMap.range (mfderiv IK IG
      (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)
      (1 : C.preimage (cartanFixedSubgroup θ))).toLinearMap := by
    rw [hRange]
    apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG G) _ _).mpr
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ sl2CompactGenerator).symm
  obtain ⟨γ, hγ, hu⟩ := exists_unique_normalizedRootRotation_of_mem_range
    (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype) hi φ hZ
  refine ⟨φ, γ, hφ, hH, hE, hτ, hγ, hu, ?_, ?_⟩
  · exact fun t ↦ oneParameter_eq_lieGroupExp hγ.1 hγ.2.1 hγ.2.2.1 t
  · intro ψ δ hψ hψE hψτ hδ
    have hs := hγ.eq_or_reverse_of_generator_eq_or_eq_neg hδ hi
      (derived_cartan_root_generator_eq_or_eq_neg b (mulAutDifferential θ hθ hθi) hb α
        φ ψ hφ hψ hE hψE hτ hψτ)
    refine ⟨hs, ?_⟩
    rcases hs with h | h
    · exact Or.inl (congrFun h Real.pi)
    · exact Or.inr ((congrFun h Real.pi).trans (hγ.map_neg Real.pi))

end Langlands.RealCoveringGroups
