import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverHomomorphism
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticRootRotationPeriods
import Mathlib.GroupTheory.OrderOfElement

/-!
# Constructed smooth rank-one lifts and their rotations

The home cluster is `unitary_shimura.rank_one_cover_factorization` and
`unitary_shimura.integrated_root_rotation_periods`, in
`RepresentationTheory.RealCoveringGroups`. These results combine the
covering construction used after ABPTV (4.3), p. 710, with the periods and
squares following (4.7), p. 711, and the spectral assertion on p. 712.

For a given smooth homomorphism from the original real special linear
group, the actual lifted homomorphism and its smooth rotation are
constructed. The target local-diffeomorphism property follows from its
existing smooth double-cover predicate, with the original atlases. No
lift, target curve, or period is an assumption of this construction.

The last two results apply the construction to an existing normalized
compact rotation, deriving its four-pi period and half-integral spectrum
from a given base homomorphism with the specified differential. They do
not construct the base algebraic root homomorphism or identify its value
at minus one with an algebraic coroot.

## Conversion glossary

The source is the already constructed quotient `Sl2UniversalCover ⧸
sl2FourPiSubgroup`, with its proved group law, topology, and smooth atlas.
The target compact group is the original `C.preimage K`; its inclusion
is the existing subgroup inclusion. No replacement group or infinitesimal
representation is introduced.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {G E EG HG EE HE : Type*}
  [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IG : ModelWithCorners ℝ EG HG} {IE : ModelWithCorners ℝ EE HE}
  [ChartedSpace HG G] [ChartedSpace HE E]

section SmoothCover

variable [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EE]
  [LieGroup IG ∞ G] [LieGroup IE ∞ E]
  [BoundarylessManifold IG G] [BoundarylessManifold IE E] [T2Space G] [T2Space E]

/-- The existing smooth double-cover hypotheses imply existence and uniqueness
of the smooth rank-one lift, without an additional local-diffeomorphism hypothesis.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem IsLieGroupDoubleCover.existsUnique_smooth_rankOneCoverLift
    {C : RealCoveringGroup.AlgebraicDoubleCover G E}
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f) :
    ∃! F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧
      C.proj.comp F = f.comp sl2DoubleCover.proj :=
  Langlands.RealCoveringGroups.existsUnique_smooth_rankOneCoverLift
    C hC.1 f hC.isLocalDiffeomorph hf

/-- A given smooth base homomorphism determines a constructed smooth lifted
rotation, with the actual projection, periods, square, and metaplectic alternatives.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem exists_smooth_rankOneLift_with_rotation
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f) :
    ∃ F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ F ∧
      C.proj.comp F = f.comp sl2DoubleCover.proj ∧
      let γ := fun t : ℝ ↦ F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)
      ContMDiff 𝓘(ℝ, ℝ) IE ∞ γ ∧
      γ 0 = 1 ∧ (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
      (∀ t : ℝ, C.proj (γ t) = f (sl2Rotation t)) ∧
      γ (4 * Real.pi) = 1 ∧ γ (2 * Real.pi) = F sl2DoubleCover.z ∧
      (γ Real.pi) ^ 2 = F sl2DoubleCover.z ∧
      (IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover F ↔ (γ Real.pi) ^ 2 = C.z) ∧
      (¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover F ↔ γ (2 * Real.pi) = 1) := by
  obtain ⟨F, ⟨hF, hd⟩, _⟩ := hC.existsUnique_smooth_rankOneCoverLift f hf
  refine ⟨F, hF, hd, hF.comp (contMDiff_sl2RotationLift _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sl2RotationLift_zero, map_one]
  · intro s t
    simp only [sl2RotationLift_add, map_mul]
  · intro t
    have h := DFunLike.congr_fun hd (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)
    simpa only [MonoidHom.comp_apply, sl2RotationLift_proj] using h
  · simp only [sl2RotationLift_four_pi, map_one]
  · dsimp only
    rw [sl2RotationLift_two_pi_eq_z]
  · rw [← map_pow, sl2RotationLift_pi_sq]
  · exact isMetaplecticRankOneMap_iff_image_sq_eq_kernel sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph C F hF f hd _
      (sl2RotationLift_pi_sq _ _)
  · dsimp only
    rw [sl2RotationLift_two_pi_eq_z]
    rw [isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph F hF, not_not]

end SmoothCover

omit [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E] in
/-- An element whose square is the original nontrivial double-cover kernel
element has exact order four.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem doubleCover_orderOf_eq_four_of_sq_eq_z
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) {x : E}
    (hx : x ^ 2 = C.z) : orderOf x = 4 := by
  have hn : x ^ 2 ≠ 1 := by rw [hx]; exact C.z_ne_one
  have hf : x ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hx, pow_two, C.z_mul_z]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hn hf

section Normalized
variable [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G] [CompleteSpace EG]
  {FK HK : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ FK HK}

local instance liftedRotationTargetLieGroupMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- A normalized compact rotation has the four-pi period as soon as its
Lie homomorphism is integrated by a given smooth base map. The source cover
and lifted homomorphism are constructed in the proof.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem IsNormalizedRootRotation.four_pi_of_integrates
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K : Subgroup G) [ChartedSpace HK (C.preimage K)]
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → C.preimage K}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 X = φ (sl2TangentLieEquiv X)) :
    γ (4 * Real.pi) = 1 := by
  obtain ⟨F, ⟨hF, hd⟩, _⟩ := existsUnique_rankOneCoverLift C hC f hf.continuous
  have h := congrFun (rootRotation_eq_sl2RotationLift_of_differential
    sl2DoubleCover sl2DoubleCover_isCoveringMap C hC K φ γ hγ hi F hF f hf hd hdf)
    (4 * Real.pi)
  apply Subtype.ext
  simpa only [sl2RotationLift_four_pi, map_one, Subgroup.coe_one] using h

end Normalized

section NormalizedSpectrum
variable [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G] [CompleteSpace EG]
  {FK HK V : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ FK HK}
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance liftedRotationSpectrumLieGroupMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- The constructed lift and source period give half-integral eigenvalues of
the actual imaginary compact representation differential, without a supplied
covering lift or period.

Blueprint: unitary_shimura.integrated_root_rotation_periods
-/
theorem IsNormalizedRootRotation.half_integral_eigenvalue_of_integrates
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (K : Subgroup G) [ChartedSpace HK (C.preimage K)]
    {φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {γ : ℝ → C.preimage K}
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 X = φ (sl2TangentLieEquiv X))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ (C.preimage K) V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) (z : ℂ)
    (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := IK) γ hγ.2.1)).HasEigenvalue z) :
    ∃ n : ℤ, z = (n : ℂ) / 2 := by
  exact four_pi_period_imaginary_eigenvalue hV ρ hρ γ hγ.1 hγ.2.1 hγ.2.2.1
    (hγ.four_pi_of_integrates C hC K hi f hf hdf) z hz

end NormalizedSpectrum
end Langlands.RealCoveringGroups
