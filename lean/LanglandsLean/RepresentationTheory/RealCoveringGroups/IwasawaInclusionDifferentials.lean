import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import Mathlib.LinearAlgebra.Prod

/-!
# The sum of the original Iwasawa inclusion differentials

The differential image of the actual Cartan fixed subgroup is its fixed
Lie subalgebra. The generalized-weight complement then gives bijectivity
of the sum of the two original inclusion differentials from the root-space
description of the original inducing differential image.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold LieGroup

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original inducing and fixed-subgroup inclusions have bijective
tangent sum once the inducing differential image is the split Cartan plus
the positive root spaces. The fixed-subgroup image and injectivity of
both inclusion differentials are conclusions of the proof.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem bijective_tangent_sum_cartanFixedSubgroup
    {G EG EB EK : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (θ : MulAut G) (hinv : Function.Involutive θ)
    (hθ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hθi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    (B : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (cartanFixedSubgroup θ).subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(x : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (H : a) (hH : ∀ α : a.root, (α.1 : a → ℝ) H ≠ 0)
    (hrange : (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).toLinearMap.range =
      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) :
    Function.Bijective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) (cartanFixedSubgroup θ).subtype 1)) := by
  let dB := (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).toLinearMap
  let dK := (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) (cartanFixedSubgroup θ).subtype 1).toLinearMap
  have hcomp : IsCompl dB.range dK.range := by
    rw [show dB.range = _ from hrange,
      show dK.range = _ from range_mfderiv_cartanFixedSubgroup θ hθ hθi hK]
    exact isCompl_cartan_sup_positiveRootSpaces_fixed_of_involutive a H hH
      (mulAutDifferential θ hθ hθi) (mfderiv_one_involutive θ hθ hinv) ha
  let : Finite B.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  let : Finite (cartanFixedSubgroup θ).subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  have hBi : Function.Injective dB := injective_mfderiv_of_finite_ker B.subtype hB
  have hKi : Function.Injective dK :=
    injective_mfderiv_of_finite_ker (cartanFixedSubgroup θ).subtype hK
  change Function.Bijective (dB.coprod dK)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_coprod_of_disjoint_range dB dK hcomp.disjoint,
      LinearMap.ker_eq_bot.mpr hBi, LinearMap.ker_eq_bot.mpr hKi]
    simp
  · apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_coprod, hcomp.sup_eq_top]

end Langlands.RealCoveringGroups
