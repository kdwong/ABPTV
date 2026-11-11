import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialAdjointQuartic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic

/-! # Half and quarter rotations under the quartic adjoint identity -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance adjointQuarticMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

set_option backward.isDefEq.respectTransparency false in
/-- The half and quarter adjoint rotations under the quartic identity
in a Lie group with a faithful smooth realization in Banach algebra units.

Blueprint: unitary_shimura.quartic_compact_adjoint
-/
theorem lieAdjoint_lieGroupExp_quarter_and_half_of_quartic
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Z X : GroupLieAlgebra I G)
    (h4 : let T := LieAlgebra.ad ℝ (GroupLieAlgebra I G) Z
          T (T (T (T X))) + (10 : ℝ) • T (T X) + (9 : ℝ) • X = 0) :
    let T := LieAlgebra.ad ℝ (GroupLieAlgebra I G) Z
    (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) ((Real.pi / 2) • Z)) X =
      (1 / 6 : ℝ) • (T (T (T X)) + (7 : ℝ) • T X)) ∧
    (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Real.pi • Z)) X = -X) := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  let S := LinearMap.mulLeft ℝ (d Z) - LinearMap.mulRight ℝ (d Z)
  have hd : S (S (S (S (d X)))) + (10 : ℝ) • S (S (d X)) + (9 : ℝ) • d X = 0 := by
    simpa only [LieAlgebra.ad_apply, map_add, map_smul, map_zero, d.map_lie, Ring.lie_def, S,
      LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using congrArg d h4
  constructor
  · apply (lieAdjoint_lieGroupExp_smul_eq_iff ρ hρ hρi Z X _ (Real.pi / 2)).mpr
    change NormedSpace.exp ((Real.pi / 2) • d Z) * d X *
      NormedSpace.exp ((-(Real.pi / 2)) • d Z) = d _
    rw [exp_conj_pi_div_two_eq_of_adjoint_quartic _ _ hd]
    simp only [LieAlgebra.ad_apply, map_smul, map_add, d.map_lie, Ring.lie_def,
      LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  · apply (lieAdjoint_lieGroupExp_smul_eq_iff ρ hρ hρi Z X _ Real.pi).mpr
    change NormedSpace.exp (Real.pi • d Z) * d X * NormedSpace.exp ((-Real.pi) • d Z) = d (-X)
    rw [exp_conj_pi_eq_neg_of_adjoint_quartic _ _ hd, map_neg]

end Langlands.RealCoveringGroups
