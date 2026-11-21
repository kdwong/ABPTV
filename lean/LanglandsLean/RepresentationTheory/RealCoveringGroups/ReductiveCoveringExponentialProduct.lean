import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization

/-! # The central and derived exponential subgroups of a reductive cover -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The product of the exponential subgroups of the center and the derived
ideal exhausts the identity component of a reductive covering group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_center_derived_exponentialSubgroup_product_eq_identityComponent_of_cover
    {E F G H A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r)
    (hri : Function.Injective r) :
    let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
    let Z := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (center ℝ 𝔤).toSubmodule
    let D := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) (derivedSeries ℝ 𝔤 1).toSubmodule
    ∃ hc : ∀ z : Z, ∀ d : D, Commute (z : G) (d : G),
      ((MonoidHom.noncommCoprod Z.subtype D.subtype hc).range : Set G) =
        connectedComponent (1 : G) := by
  intro 𝔤 Z D
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ E)
  refine exists_exponentialSubgroup_product_eq_identityComponent_of_cover p hp hps r hr hri
    (center ℝ 𝔤).toSubmodule (derivedSeries ℝ 𝔤 1).toSubmodule ?_ ?_
  · exact (LieSubmodule.isCompl_toSubmodule.mpr
      (isCompl_center_derivedSeries (K := ℝ) (L := 𝔤))).sup_eq_top
  · intro X hX Y _
    have h := (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 X).mp hX Y
    rw [← lie_skew X Y, h, neg_zero]

end Langlands.RealCoveringGroups
