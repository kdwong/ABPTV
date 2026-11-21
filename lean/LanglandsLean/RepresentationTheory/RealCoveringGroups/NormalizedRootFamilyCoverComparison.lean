import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration

/-! # Comparison of the same normalized root family in two covers -/

noncomputable section

open LieAlgebra RealCoveringGroup
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {G EG HG : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  {E₁ E₂ : Type*} [Group E₁] [Group E₂] [TopologicalSpace E₁] [TopologicalSpace E₂] [T2Space E₂]
  {C₁ : AlgebraicDoubleCover G E₁} {C₂ : AlgebraicDoubleCover G E₂}
  {B : Subgroup G} {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ}
  {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K[" C ", " θ "]" => (AlgebraicDoubleCover.preimage C (cartanFixedSubgroup θ))
local notation "M[" θ ", " B "]" => (compactCartanIntersection θ B)

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  {EK₁ HK₁ EK₂ HK₂ : Type*}
  [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [TopologicalSpace HK₁]
  [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [CompleteSpace EK₂]
  [FiniteDimensional ℝ EK₂] [TopologicalSpace HK₂]
  {IK₁ : ModelWithCorners ℝ EK₁ HK₁} {IK₂ : ModelWithCorners ℝ EK₂ HK₂}
  [ChartedSpace HK₁ K[C₁, θ]] [LieGroup IK₁ ∞ K[C₁, θ]] [CompactSpace K[C₁, θ]]
  [ChartedSpace HK₂ K[C₂, θ]] [LieGroup IK₂ ∞ K[C₂, θ]] [CompactSpace K[C₂, θ]]
  [BoundarylessManifold IK₂ K[C₂, θ]]

local instance coverComparisonMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance coverComparisonFiniteDimensional : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

set_option backward.isDefEq.respectTransparency false in
/-- The same normalized rank-one Lie homomorphisms give a normalized root
family in any second cover of the original group. Their projected
one-parameter subgroups are unchanged. -/
theorem IsNormalizedRootFamily.exists_for_second_cover
    {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    {r₁ : a.root → ℝ → K[C₁, θ]}
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK₁) (IA := IA)
      C₁ B (cartanFixedSubgroup θ) M[θ, B] θ hθ hθi a φ r₁)
    (hp : IsCoveringMap (C₂.proj : E₂ → G))
    (hi : ContMDiff IK₂ IG ∞ (C₂.proj.comp K[C₂, θ].subtype))
    (f : a.root → RealSL 2 →* G)
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f j))
    (hdf : ∀ j (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f j) 1 X = φ j (sl2TangentLieEquiv X)) :
    ∃ r₂ : a.root → ℝ → K[C₂, θ],
      IsNormalizedRootFamily (IG := IG) (IK := IK₂) (IA := IA)
        C₂ B (cartanFixedSubgroup θ) M[θ, B] θ hθ hθi a φ r₂ ∧
      ∀ j t, C₂.proj (r₂ j t : E₂) = C₁.proj (r₁ j t : E₁) := by
  classical
  let i := C₂.proj.comp K[C₂, θ].subtype
  let : Finite i.ker := preimage_proj_comp_ker_finite C₂ (cartanFixedSubgroup θ)
  have hrange := range_mfderiv_preimage_cartanFixedSubgroup θ C₂ hθ hθi hp hi
  have hZ (j : a.root) :
      normalizedRootGenerator (φ j) ∈ LinearMap.range (mfderiv IK₂ IG i 1).toLinearMap := by
    rw [show LinearMap.range (mfderiv IK₂ IG i 1).toLinearMap = _ from hrange]
    apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG G) _ _).mpr
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (((hR.2.2.2.2.2 j).1.2.2.2.2.2) sl2CompactGenerator).symm
  have hex (j : a.root) : ∃ r : ℝ → K[C₂, θ],
      IsNormalizedRootRotation (IG := IG) (IK := IK₂) i (φ j) r :=
    (exists_unique_normalizedRootRotation_of_mem_range i hi (φ j) (hZ j)).exists
  choose r₂ h₂ using hex
  have hproj (j : a.root) (t : ℝ) : C₂.proj (r₂ j t : E₂) = C₁.proj (r₁ j t : E₁) := by
    let H := hR.2.2.2.2.2 j
    exact (congrFun ((h₂ j).project_eq_map_sl2Rotation hi (f j) (hf j) (hdf j)) t).trans
      (congrFun (H.2.1.project_eq_map_sl2Rotation H.1.1 (f j) (hf j) (hdf j)) t).symm
  refine ⟨r₂, ⟨rfl, rfl, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, fun j ↦ ?_⟩, hproj⟩
  let H := hR.2.2.2.2.2 j
  refine ⟨⟨hi, H.1.2.1, H.1.2.2.1, H.1.2.2.2.1, hZ j, H.1.2.2.2.2.2⟩, h₂ j, ?_⟩
  change C₂.proj (r₂ j Real.pi : E₂) ∈ M[θ, B]
  rw [hproj]
  exact H.2.2

end Langlands.RealCoveringGroups
