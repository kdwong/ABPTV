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

set_option backward.isDefEq.respectTransparency false in
/-- A smooth homomorphism has bijective differential on the indicated
subgroups when its ambient differential is bijective and their
inclusion images satisfy the inverse-image identity.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem bijective_homLieDifferential_of_subgroup_square
    {E F U V G H S T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [Group S] [TopologicalSpace S] [ChartedSpace U S] [LieGroup 𝓘(ℝ, U) ∞ S]
    [Group T] [TopologicalSpace T] [ChartedSpace V T] [LieGroup 𝓘(ℝ, V) ∞ T]
    (p : G →* H) (q : S →* T) (i : S →* G) (j : T →* H)
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (hq : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, V) ∞ q)
    (hi : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, E) ∞ i)
    (hj : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ j)
    (hsq : p.comp i = j.comp q) :
    let dp := LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) p
    let dq := LieGroups.homLieDifferential (I := 𝓘(ℝ, U)) (J := 𝓘(ℝ, V)) q
    let di := LieGroups.homLieDifferential (I := 𝓘(ℝ, U)) (J := 𝓘(ℝ, E)) i
    let dj := LieGroups.homLieDifferential (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, F)) j
    Function.Bijective dp → Function.Injective di → Function.Injective dj →
    di.toLinearMap.range = dj.toLinearMap.range.comap dp.toLinearMap →
    Function.Bijective dq := by
  intro dp dq di dj hdp hdi hdj hr
  have hcomp : dp.comp di = dj.comp dq := by
    rw [← LieGroups.homLieDifferential_comp i p hi hp, hsq,
      LieGroups.homLieDifferential_comp q j hq hj]
  have hcompApply (X : U) : dp (di X) = dj (dq X) := DFunLike.congr_fun hcomp X
  constructor
  · intro X Y hXY
    apply hdi (hdp.injective ?_)
    rw [hcompApply, hcompApply, hXY]
  · intro Y
    obtain ⟨X, hX⟩ := hdp.surjective (dj Y)
    have hmem : X ∈ di.toLinearMap.range := by
      rw [hr]
      exact ⟨Y, hX.symm⟩
    obtain ⟨Z, hZ⟩ := hmem
    exact ⟨Z, hdj ((hcompApply Z).symm.trans (hZ ▸ hX))⟩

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4700000 in
/-- Projection of the tangent space of the covering Borel gives the
full base Borel tangent image. The logarithm on that tangent space is
the pullback of the given base logarithm.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem covering_borel_differential_range_and_logarithm
    {EG E EB G Ghat A : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [IsTopologicalGroup Ghat]
    [ChartedSpace E Ghat] [LieGroup 𝓘(ℝ, E) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, E)) (IG := 𝓘(ℝ, EG)) C)
    (B : Subgroup G) [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ B.subtype)
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c : a ≃ₗ[ℝ] A)
    (hcartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩) :
    let Bhat := C.preimage B
    let := coverPreimageChartedSpace (V := EB) C B hC.1
    let := coverPreimage_lieGroup (V := EB) C B hC.1
    let π := C.proj.subgroupComap B
    let loghat := logA.comp π
    let d := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp Bhat.subtype) 1
    ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ Bhat.subtype ∧
    ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun b : Bhat ↦ (loghat b).toAdd) ∧
    d.toLinearMap.range = (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).toLinearMap.range ∧
    ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) Bhat) (hY : d Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : Bhat ↦ (loghat b).toAdd) 1 Y = c ⟨d Y, hY⟩ := by
  intro Bhat cBhat hLBhat π loghat d
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : ChartedSpace EB (B.comap C.proj) := cBhat
  let : LieGroup 𝓘(ℝ, EB) ∞ (B.comap C.proj) := hLBhat
  have hdπ := coverPreimage_proj_isLocalDiffeomorph (V := EB) C B hC.1
  have hi := (coveringPreimage_subtype_smooth_and_differential_range C.proj hC.1
    hC.isLocalDiffeomorph B hB).1
  have hcomp : C.proj.comp Bhat.subtype = B.subtype.comp π := rfl
  let dπ := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) π 1
  let dB := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1
  have hd : d = dB.comp dπ := by
    change LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp Bhat.subtype) = _
    rw [hcomp, LieGroups.homLieDifferential_comp π B.subtype hdπ.contMDiff hB]
    rfl
  obtain ⟨r, _, hr, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph
    𝓘(ℝ, EB) 𝓘(ℝ, EB) π hdπ
  have hs : Function.Surjective dπ := fun Y ↦
    ⟨r.symm Y, (hr (r.symm Y)).symm.trans (r.apply_symm_apply Y)⟩
  refine ⟨hi, hlog.comp hdπ.contMDiff, ?_, ?_⟩
  · ext Z
    constructor
    · rintro ⟨Y, hY⟩
      change d Y = Z at hY
      exact ⟨dπ Y, (DFunLike.congr_fun hd Y).symm.trans hY⟩
    · rintro ⟨Y, hY⟩
      obtain ⟨X, hX⟩ := hs Y
      change dB Y = Z at hY
      exact ⟨X, (DFunLike.congr_fun hd X).trans ((congrArg dB hX).trans hY)⟩
  · intro Y hY
    have hchain := mfderiv_comp_apply_of_eq (1 : Bhat)
      (hlog.mdifferentiableAt (x := (1 : B)) (by simp))
      (hdπ.contMDiff.mdifferentiableAt (x := (1 : Bhat)) (by simp)) (map_one π) Y
    have he : d Y = dB (dπ Y) := DFunLike.congr_fun hd Y
    have hmem : dB (dπ Y) ∈ a := he ▸ hY
    exact hchain.trans ((hcartan (dπ Y) hmem).trans (congrArg c (Subtype.ext he.symm)))

end Langlands.RealCoveringGroups
