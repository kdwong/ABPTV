import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence

/-!
# The actual differential image of an original covering inverse image

The existing pullback atlas is applied to the actual subgroup-restricted
covering. The original subgroup operations and subspace topology are
retained. The original inclusion differential is the full inverse image
of the original base inclusion differential under the actual covering
differential.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalCoveringSubgroupRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The original inverse-image subgroup has a smooth original inclusion,
whose actual differential image is the inverse image under the actual
covering differential of the original base subgroup's Lie image.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem coveringPreimage_subtype_smooth_and_differential_range
    {EG EE ES G E : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E] [T2Space E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (hpd : IsLocalDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) ∞ p)
    (S : Subgroup G) [ChartedSpace ES S] [LieGroup 𝓘(ℝ, ES) ∞ S]
    (hi : ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EG) ∞ (S.subtype : S → G)) :
    let q := p.subgroupComap S
    let hq : IsCoveringMap (q : S.comap p → S) := hp.restrictPreimage (S : Set G)
    let charts := localHomeomorphPullbackChartedSpace (V := ES) hq.isLocalHomeomorph
    let := charts
    let lie := localHomeomorphPullback_lieGroup (V := ES) q hq.isLocalHomeomorph
    let := lie
    ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EE) ∞ ((S.comap p).subtype : S.comap p → E) ∧
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EE))
        (S.comap p).subtype).toLinearMap.range =
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG))
          S.subtype).toLinearMap.range.comap
            (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) p).toLinearMap := by
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EE := FiniteDimensional.complete ℝ EE
  let : CompleteSpace ES := FiniteDimensional.complete ℝ ES
  let q := p.subgroupComap S
  have hq : IsCoveringMap (q : S.comap p → S) := hp.restrictPreimage (S : Set G)
  let charts := localHomeomorphPullbackChartedSpace (V := ES) hq.isLocalHomeomorph
  let := charts
  let lie := localHomeomorphPullback_lieGroup (V := ES) q hq.isLocalHomeomorph
  let := lie
  have hqd : IsLocalDiffeomorph 𝓘(ℝ, ES) 𝓘(ℝ, ES) ∞ q :=
    localHomeomorphPullback_isLocalDiffeomorph (V := ES) hq.isLocalHomeomorph
  let j := (S.comap p).subtype
  have hcomm : (p : E → G) ∘ j = S.subtype ∘ q := rfl
  have hj : ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EE) ∞ j := by
    have hcomp : ContMDiff 𝓘(ℝ, ES) 𝓘(ℝ, EG) ∞ ((p : E → G) ∘ j) := by
      rw [hcomm]
      exact hi.comp hqd.contMDiff
    intro x
    exact contMDiffAt_of_comp_of_injective_mfderiv (hpd (j x)).contMDiffAt
      ((hpd (j x)).mfderivToContinuousLinearEquiv (by simp)).injective
      continuous_subtype_val.continuousAt (hcomp x)
  let dp := LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG)) p
  let dj := LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EE)) j
  let di := LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, EG)) S.subtype
  let dq := LieGroups.homLieDifferential (I := 𝓘(ℝ, ES)) (J := 𝓘(ℝ, ES)) q
  have hchain : dp.comp dj = di.comp dq := by
    rw [← LieGroups.homLieDifferential_comp j p hj hpd.contMDiff,
      ← LieGroups.homLieDifferential_comp q S.subtype hqd.contMDiff hi]
    rfl
  obtain ⟨r, _, hr, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph 𝓘(ℝ, EE) 𝓘(ℝ, EG) p hpd
  obtain ⟨rS, _, hrS, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph 𝓘(ℝ, ES) 𝓘(ℝ, ES) q hqd
  have hdp : Function.Injective dp := by
    intro X Y hXY
    apply r.injective
    exact (hr X).trans (hXY.trans (hr Y).symm)
  have hdq : Function.Surjective dq := by
    intro X
    exact ⟨rS.symm X, (hrS _).symm.trans (rS.apply_symm_apply X)⟩
  have hchainApply (X : GroupLieAlgebra 𝓘(ℝ, ES) (S.comap p)) :
      dp (dj X) = di (dq X) :=
    congrArg (fun f ↦ f X) hchain
  refine ⟨hj, ?_⟩
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨dq Y, (hchainApply Y).symm⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨Z, hZ⟩ := hdq Y
    refine ⟨Z, ?_⟩
    exact hdp ((hchainApply Z).trans ((congrArg di hZ).trans hY))

end Langlands.RealCoveringGroups
