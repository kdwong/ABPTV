import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import LieGroups.HomomorphismLieAlgebra

/-! # The negative Killing form on a compact differential image -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E F H J₀ L G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace J₀]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F J₀}
  [Group L] [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L]
  [Group G] [TopologicalSpace G] [ChartedSpace J₀ G] [LieGroup J ∞ G]

local instance compactImageLieGroupRegularity : LieGroup J (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔩" => GroupLieAlgebra I L
local notation "𝔤" => GroupLieAlgebra J G

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism with injective differential into the fixed
subalgebra of a Cartan involution supplies a positive definite symmetric
adjoint-invariant bilinear form on the Lie algebra of the domain.

Blueprint: unitary_shimura.compact_adjoint_invariant_form
-/
theorem exists_adjointInvariant_bilinForm_of_cartan_fixed
    [CompleteSpace F] [BoundarylessManifold J G]
    [FiniteDimensional ℝ 𝔤] [LieAlgebra.IsSemisimple ℝ 𝔤]
    (f : L →* G) (hf : ContMDiff I J ∞ f) (ϑ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤)
    (hϑ : IsCartanInvolution ϑ)
    (hd : Function.Injective (LieGroups.homLieDifferential (I := I) (J := J) f))
    (hfix : ∀ X : 𝔩, ϑ (LieGroups.homLieDifferential (I := I) (J := J) f X) =
      LieGroups.homLieDifferential (I := I) (J := J) f X) :
    ∃ B : LinearMap.BilinForm ℝ 𝔩, B.IsSymm ∧ (∀ X ≠ 0, 0 < B X X) ∧
      (∀ g : L, ∀ X Y : 𝔩,
        B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y) := by
  let d := LieGroups.homLieDifferential (I := I) (J := J) f
  let B : LinearMap.BilinForm ℝ 𝔩 :=
    -(killingForm ℝ 𝔤).compl₁₂ d.toLinearMap d.toLinearMap
  refine ⟨B, ⟨?_⟩, ?_, ?_⟩
  · intro X Y
    exact congrArg Neg.neg (LieModule.traceForm_comm ℝ 𝔤 𝔤 (d X) (d Y))
  · intro X hX
    have hne : d X ≠ 0 := by
      intro h
      exact hX (hd (h.trans d.map_zero.symm))
    have hp := hϑ.2 (d X) hne
    change 0 < -killingForm ℝ 𝔤 (d X) (ϑ (d X)) at hp
    rw [hfix] at hp
    exact hp
  · intro g X Y
    change -killingForm ℝ 𝔤 (d (LieGroups.lieAdjoint (I := I) g X))
      (d (LieGroups.lieAdjoint (I := I) g Y)) = -killingForm ℝ 𝔤 (d X) (d Y)
    have hnat (Z : 𝔩) : d (LieGroups.lieAdjoint (I := I) g Z) =
        LieGroups.lieAdjointEquiv (I := J) (f g) (d Z) :=
      LieGroups.homLieDifferential_adjoint f hf g Z
    rw [hnat, hnat, LieAlgebra.killingForm_of_equiv_apply]

end Langlands.RealCoveringGroups
