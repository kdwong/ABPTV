import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedCoinducedPullback
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Algebra.Lie.BaseChange

/-!
# The actual real and complex covering differential

A homomorphism that is a smooth local diffeomorphism has a bijective actual
identity differential. Its bracket-preserving real and complexifications
are the Lie equivalences used in the principal-series comparison.
-/

noncomputable section

open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

local instance coveringLieEquivalenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual homomorphism differential of a smooth local diffeomorphism
is a real Lie equivalence, and its actual scalar extension is a complex Lie
equivalence with the prescribed formula on pure tensors.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_complex_lieEquiv_of_localDiffeomorph
    {Ehat Hhat E H Ghat G : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [TopologicalSpace Hhat] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    (p : Ghat →* G) (hd : IsLocalDiffeomorph Ihat I ∞ p) :
    ∃ (r : GroupLieAlgebra Ihat Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ X, r X = LieGroups.homLieDifferential (I := Ihat) (J := I) p X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := Ihat) (J := I) p).toLinearMap X) ∧
      ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X := by
  let d := LieGroups.homLieHom (I := Ihat) (J := I) p hd.contMDiff
  have hb : Function.Bijective d := by
    exact ((hd (1 : Ghat)).mfderivToContinuousLinearEquiv (by simp)).bijective
  let r := LieEquiv.ofBijective d hb
  let c : (ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    { r.toLinearEquiv.baseChange ℝ ℂ _ _ with
      map_lie' := (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) d).map_lie' }
  refine ⟨r, c, (fun _ ↦ rfl), ?_, ?_⟩
  · intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul z X => rfl
    | add X Y hX hY => simp only [map_add, hX, hY]
  · intro z X
    rfl

end Langlands.RealCoveringGroups
