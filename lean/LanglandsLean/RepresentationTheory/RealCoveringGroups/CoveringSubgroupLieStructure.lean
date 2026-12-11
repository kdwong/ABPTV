import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Lie structure on a subgroup's covering preimage

The existing inverse-image subgroup retains its group operations and subspace
topology. Its charts are pulled back from the given Lie subgroup through the
original restricted projection. The restricted projection is a local
diffeomorphism. If the original inclusion is a smooth embedding, then so is
the inclusion upstairs. These are the covering assertions of Comparison A1.3.
-/

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section Pullback

variable {V U B : Type*} [NormedAddCommGroup V]
  [TopologicalSpace U] [TopologicalSpace B] [ChartedSpace V B]
  {f : U → B} (hf : IsLocalHomeomorph f)

private def pullbackChart (x : U) : OpenPartialHomeomorph U V :=
  (hf.localInverseAt x).symm.trans (chartAt V (f x))

private theorem pullbackChart_apply (x y : U) :
    pullbackChart hf x y = chartAt V (f x) (f y) := by
  change chartAt V (f x) ((hf.localInverseAt x).symm y) = _
  rw [hf.localInverseAt_symm]

private theorem proj_pullbackChart_symm (x : U) {z : V}
    (hz : z ∈ (pullbackChart hf x).target) :
    f ((pullbackChart hf x).symm z) = (chartAt V (f x)).symm z := by
  have hz' : (chartAt V (f x)).symm z ∈ (hf.localInverseAt x).source :=
    hz.2
  exact hf.apply_localInverseAt_of_mem hz'

/-- Pull back the target charts along the local inverse branches of a local homeomorphism. -/
@[instance_reducible]
def localHomeomorphPullbackChartedSpace : ChartedSpace V U where
  atlas := {pullbackChart hf x | x : U}
  chartAt := pullbackChart hf
  mem_chart_source x := by
    refine ⟨hf.self_mem_localInverseAt_target, ?_⟩
    change (hf.localInverseAt x).symm x ∈ (chartAt V (f x)).source
    rw [hf.localInverseAt_symm]
    exact mem_chart_source _ _
  chart_mem_atlas x := ⟨x, rfl⟩

variable [NormedSpace ℝ V]

/-- The atlas pulled back through a local homeomorphism is smooth. -/
theorem localHomeomorphPullback_isManifold [IsManifold 𝓘(ℝ, V) ∞ B] :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    IsManifold 𝓘(ℝ, V) ∞ U := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let c := chartAt V (f x)
  let d := chartAt V (f y)
  have hc : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ d d.source := contMDiffOn_chart
  have ht : ContDiffOn ℝ ∞ (d ∘ c.symm) (c.target ∩ c.symm ⁻¹' d.source) :=
    contMDiffOn_iff_contDiffOn.mp
      (hd.comp (hc.mono inter_subset_left) inter_subset_right)
  let ex := pullbackChart (V := V) hf x
  let ey := pullbackChart (V := V) hf y
  have hdom : ∀ z ∈ (ex.symm.trans ey).source,
      z ∈ c.target ∩ c.symm ⁻¹' d.source := by
    intro z hz
    have hzx : z ∈ ex.target := hz.1
    have hzy : ex.symm z ∈ ey.source := hz.2
    refine ⟨hzx.1, ?_⟩
    change c.symm z ∈ d.source
    rw [← proj_pullbackChart_symm hf x hzx]
    have h := hzy.2
    change (hf.localInverseAt y).symm (ex.symm z) ∈ d.source at h
    rwa [hf.localInverseAt_symm] at h
  apply (ht.mono (fun z hz ↦ hdom z hz.1)).congr
  intro z hz
  have hz' : z ∈ ex.target := hz.1.1
  change ey (ex.symm z) = d (c.symm z)
  dsimp only [ex, ey]
  rw [pullbackChart_apply, proj_pullbackChart_symm hf x hz']

private theorem pullback_extChartAt (x : U) :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    (extChartAt 𝓘(ℝ, V) x : U → V) = (extChartAt 𝓘(ℝ, V) (f x) : B → V) ∘ f := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  funext y
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.id_comp, Function.comp_apply]
  exact pullbackChart_apply hf x y

private theorem contMDiff_pullback_proj :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨hf.continuous.continuousAt, ?_⟩
  rw [← pullback_extChartAt hf x]
  exact contMDiffAt_extChartAt

variable {W P N : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P] [TopologicalSpace N] [ChartedSpace P N] {J : ModelWithCorners ℝ W P}

/-- For the pullback atlas, smoothness at a point is equivalent to
continuity there and smoothness after the local homeomorphism. -/
theorem contMDiffAt_into_pullback {g : N → U} {x : N} :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    ContMDiffAt J 𝓘(ℝ, V) ∞ g x ↔
      ContinuousAt g x ∧ ContMDiffAt J 𝓘(ℝ, V) ∞ (f ∘ g) x := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  constructor
  · intro hg
    exact ⟨hg.continuousAt, (contMDiff_pullback_proj hf).contMDiffAt.comp x hg⟩
  · rintro ⟨hc, hg⟩
    exact contMDiffAt_iff_target.mpr ⟨hc, by
      rw [pullback_extChartAt hf (g x)]
      exact (contMDiffAt_iff_target.mp hg).2⟩

/-- A map into a pullback atlas is smooth exactly when it is continuous
and its composition with the local homeomorphism is smooth. -/
theorem contMDiff_into_pullback {g : N → U} :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    ContMDiff J 𝓘(ℝ, V) ∞ g ↔ Continuous g ∧ ContMDiff J 𝓘(ℝ, V) ∞ (f ∘ g) := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  simp only [ContMDiff, contMDiffAt_into_pullback hf, forall_and, continuous_iff_continuousAt]

/-- A local homeomorphism is a local diffeomorphism for the pulled-back structure. -/
theorem localHomeomorphPullback_isLocalDiffeomorph :
    let := localHomeomorphPullbackChartedSpace (V := V) hf
    IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f := by
  let := localHomeomorphPullbackChartedSpace (V := V) hf
  change IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f
  intro x
  let e := (hf.localInverseAt x).symm
  have he : (e : U → B) = f := hf.localInverseAt_symm x
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, hf.self_mem_localInverseAt_target, ?_⟩
  · change ContMDiffOn _ _ ∞ e e.source
    rw [he]
    exact (contMDiff_pullback_proj hf).contMDiffOn
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_into_pullback (V := V) hf).mpr
    refine ⟨e.symm.continuousAt hy, ?_⟩
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change f (e.symm z) = z
    rw [← he]
    exact e.right_inv hz
  · intro y _
    exact congrFun he.symm y

end Pullback

section PullbackLieGroup

variable {U B V : Type*} [Group U] [Group B] [TopologicalSpace U] [TopologicalSpace B]
  [IsTopologicalGroup U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V B] [LieGroup 𝓘(ℝ, V) ∞ B]

/-- A homomorphism which is a local homeomorphism pulls back the Lie structure. -/
theorem localHomeomorphPullback_lieGroup (q : U →* B) (hq : IsLocalHomeomorph q) :
    let := localHomeomorphPullbackChartedSpace (V := V) hq
    LieGroup 𝓘(ℝ, V) ∞ U := by
  let := localHomeomorphPullbackChartedSpace (V := V) hq
  let := localHomeomorphPullback_isManifold (V := V) hq
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ q := contMDiff_pullback_proj hq
  exact {
    contMDiff_mul := (contMDiff_into_pullback (V := V) hq).mpr ⟨continuous_mul, by
      exact ((hs.comp contMDiff_fst).mul (hs.comp contMDiff_snd)).congr
        (fun x ↦ q.map_mul x.1 x.2)⟩
    contMDiff_inv := (contMDiff_into_pullback (V := V) hq).mpr ⟨continuous_inv, by
      simpa only [Function.comp_def, map_inv] using hs.inv⟩ }

end PullbackLieGroup

section EmbeddedImage

variable {U G V W : Type*} [Group U] [Group G] [TopologicalSpace U] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V U]
  (f : U →* G) (hf : IsEmbedding f)

private def imageHomeomorph : U ≃ₜ f.range :=
  (MonoidHom.ofInjective hf.injective).toEquiv.toHomeomorphOfIsInducing
    (hf.codRestrict (f.range : Set G) (fun x ↦ ⟨x, rfl⟩)).isInducing

/-- Transport the source charts to the actual image subgroup with its inherited topology. -/
@[instance_reducible]
def embeddedImageChartedSpace : ChartedSpace V f.range :=
  localHomeomorphPullbackChartedSpace (imageHomeomorph f hf).symm.isLocalHomeomorph

/-- The transported charts give the actual image subgroup a Lie structure. -/
theorem embeddedImage_lieGroup [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, V) ∞ U] :
    let := embeddedImageChartedSpace (V := V) f hf
    LieGroup 𝓘(ℝ, V) ∞ f.range := by
  let q := (MonoidHom.ofInjective hf.injective).symm.toMonoidHom
  have hq : IsLocalHomeomorph q := (imageHomeomorph f hf).symm.isLocalHomeomorph
  exact localHomeomorphPullback_lieGroup (V := V) q hq

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W G]

/-- If the original homomorphism is smooth with injective differentials, so is the
inclusion of its actual image with the transported charts. -/
theorem embeddedImage_subtype_smoothEmbedding
    (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f)
    (hd : ∀ x : U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x)) :
    let := embeddedImageChartedSpace (V := V) f hf
    IsEmbedding (f.range.subtype : f.range → G) ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (f.range.subtype : f.range → G) ∧
      ∀ x : f.range, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f.range.subtype x) := by
  let := embeddedImageChartedSpace (V := V) f hf
  let q := (MonoidHom.ofInjective hf.injective).symm.toMonoidHom
  have hq : IsLocalHomeomorph q := (imageHomeomorph f hf).symm.isLocalHomeomorph
  have hl : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ q :=
    localHomeomorphPullback_isLocalDiffeomorph (V := V) hq
  have heq : (f : U → G) ∘ q = f.range.subtype :=
    funext (MonoidHom.apply_ofInjective_symm hf.injective)
  have hsub : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (f.range.subtype : f.range → G) := by
    rw [← heq]
    exact hs.comp hl.contMDiff
  refine ⟨IsEmbedding.subtypeVal, hsub, fun x a b hab ↦ ?_⟩
  have he (v : TangentSpace 𝓘(ℝ, V) x) : @Eq W
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f.range.subtype x v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f (q x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) q x v)) := by
    have hc := mfderiv_comp_apply x (hs.mdifferentiableAt (by simp))
      ((hl x).mdifferentiableAt (by simp)) v
    have hm := congrArg (fun g : f.range → G ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g x v : W)) heq
    exact hm.symm.trans hc
  exact ((hl x).mfderivToContinuousLinearEquiv (by simp)).injective
    (hd (q x) ((he a).symm.trans (hab.trans (he b))))

/-- Transport to an embedded image preserves the differential image at the identity.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem embeddedImage_subtype_mfderiv_range
    (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f) :
    let := embeddedImageChartedSpace (V := V) f hf
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f.range.subtype 1).toLinearMap.range =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f 1).toLinearMap.range := by
  let := embeddedImageChartedSpace (V := V) f hf
  let q := (MonoidHom.ofInjective hf.injective).symm.toMonoidHom
  have hq : IsLocalHomeomorph q := (imageHomeomorph f hf).symm.isLocalHomeomorph
  have hl : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ q :=
    localHomeomorphPullback_isLocalDiffeomorph (V := V) hq
  have heq : (f : U → G) ∘ q = f.range.subtype :=
    funext (MonoidHom.apply_ofInjective_symm hf.injective)
  have he (v : TangentSpace 𝓘(ℝ, V) (1 : f.range)) : @Eq W
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f.range.subtype 1 v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f 1 (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) q 1 v)) := by
    have hc := mfderiv_comp_apply_of_eq 1 (hs.mdifferentiableAt (by simp))
      ((hl 1).mdifferentiableAt (by simp)) q.map_one v
    have hm := congrArg (fun g : f.range → G ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g 1 v : W)) heq
    exact hm.symm.trans hc
  dsimp only
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (he v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := ((hl 1).mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact ⟨u, (he u).trans (congrArg (fun x ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f 1 x : W)) hu)⟩

end EmbeddedImage

section CoveringPreimage

variable {G E V : Type*} [Group G] [Group E]
  [TopologicalSpace G] [TopologicalSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H : Subgroup G)
  [ChartedSpace V H] (hp : IsCoveringMap (C.proj : E → G))

/-- The original covering preimage carries the atlas pulled back from the given subgroup. -/
@[instance_reducible]
def coverPreimageChartedSpace : ChartedSpace V (C.preimage H) :=
  localHomeomorphPullbackChartedSpace (preimage_proj_isCoveringMap C H hp).isLocalHomeomorph

/-- Pulling back the subgroup atlas gives a smooth manifold on the original preimage. -/
theorem coverPreimage_isManifold [IsManifold 𝓘(ℝ, V) ∞ H] :
    let := coverPreimageChartedSpace (V := V) C H hp
    IsManifold 𝓘(ℝ, V) ∞ (C.preimage H) :=
  localHomeomorphPullback_isManifold (preimage_proj_isCoveringMap C H hp).isLocalHomeomorph

/-- In the lifted structure the original restricted projection is a local diffeomorphism. -/
theorem coverPreimage_proj_isLocalDiffeomorph :
    let := coverPreimageChartedSpace (V := V) C H hp
    IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun x : C.preimage H ↦ C.proj.subgroupComap H x) :=
  localHomeomorphPullback_isLocalDiffeomorph (V := V)
    (f := fun x : C.preimage H ↦ C.proj.subgroupComap H x)
    (preimage_proj_isCoveringMap C H hp).isLocalHomeomorph

/-- The lifted structure is a Lie structure for the existing subgroup operations. -/
theorem coverPreimage_lieGroup [IsTopologicalGroup E] [LieGroup 𝓘(ℝ, V) ∞ H] :
    let := coverPreimageChartedSpace (V := V) C H hp
    LieGroup 𝓘(ℝ, V) ∞ (C.preimage H) := by
  let q : C.preimage H →* H := C.proj.subgroupComap H
  let hq : IsLocalHomeomorph (q : C.preimage H → H) :=
    (preimage_proj_isCoveringMap C H hp).isLocalHomeomorph
  exact localHomeomorphPullback_lieGroup (V := V) q hq

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace W E] [ChartedSpace Z G]

/-- The original inclusion of the covering preimage is an embedding with smooth map
and injective differential if the original subgroup inclusion has these properties. -/
theorem coverPreimage_subtype_smoothEmbedding
    (hpd : IsLocalDiffeomorph 𝓘(ℝ, W) 𝓘(ℝ, Z) ∞ (C.proj : E → G))
    (hi : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Z) ∞ (H.subtype : H → G))
    (hid : ∀ x : H, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Z) H.subtype x)) :
    let := coverPreimageChartedSpace (V := V) C H hp
    IsEmbedding ((C.preimage H).subtype : C.preimage H → E) ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ ((C.preimage H).subtype : C.preimage H → E) ∧
      ∀ x : C.preimage H, Function.Injective
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (C.preimage H).subtype x) := by
  let := coverPreimageChartedSpace (V := V) C H hp
  let j := (C.preimage H).subtype
  let q : C.preimage H →* H := C.proj.subgroupComap H
  have hq : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (q : C.preimage H → H) :=
    coverPreimage_proj_isLocalDiffeomorph (V := V) C H hp
  have hcomm : (C.proj : E → G) ∘ j = H.subtype ∘ q := rfl
  have hcomp : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Z) ∞ ((C.proj : E → G) ∘ j) := by
    rw [hcomm]
    exact hi.comp hq.contMDiff
  have hj : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ j := fun x ↦
    contMDiffAt_of_comp_of_injective_mfderiv (hpd (j x)).contMDiffAt
      ((hpd (j x)).mfderivToContinuousLinearEquiv (by simp)).injective
      continuous_subtype_val.continuousAt (hcomp x)
  refine ⟨IsEmbedding.subtypeVal, hj, fun x a b hab ↦ ?_⟩
  have hd (v : TangentSpace 𝓘(ℝ, V) x) :
      mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Z) C.proj (j x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j x v) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Z) H.subtype (q x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) q x v) := by
    have hleft := mfderiv_comp_apply x ((hpd (j x)).mdifferentiableAt (by simp))
      (hj.contMDiffAt.mdifferentiableAt (by simp)) v
    have hright := mfderiv_comp_apply x (hi.contMDiffAt.mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp)) v
    exact hleft.symm.trans hright
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j x a = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) j x b at hab
  have he : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) q x a = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) q x b :=
    hid (q x) (by rw [← hd a, ← hd b, hab])
  exact ((hq x).mfderivToContinuousLinearEquiv (by simp)).injective he

end CoveringPreimage

end Langlands.RealCoveringGroups
