import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2TangentSpace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The smooth structure on the actual connected rank-one double cover

The home node is `unitary_shimura.connected_rank_one_rotation_period`, in
`RepresentationTheory.RealCoveringGroups`. ABPTV uses this smooth connected
source cover in the integration discussion following (4.3), p. 710, and its
rotation periods following (4.7), p. 711. The explicit atlas construction
is auxiliary background, not a separately numbered result in the paper.

The group, topology, projection, and distinguished kernel element are the
ones already constructed in `RankOneCoverConstruction`. Only the compatible
smooth atlas is added. More generally, an actual topological covering
homomorphism q to the original matrix SL2 pulls its atlas back through q.
The fixed global coordinate map is the existing `sl2Coordinates`.

## Conversion glossary

For the local homeomorphism `sl2Coordinates ∘ q`, the charts are the inverses
of its existing local inverse branches. Their forward functions are all
literally `sl2Coordinates ∘ q`, so their transition maps are identities on
their domains. The ordinary vector space `ℝ × ℝ × ℝ` is the chart model;
it does not replace the total covering group. The `let`-bound ChartedSpace
in each general assertion selects precisely this constructed atlas.

The local coordinate criterion proves that the original projection, group
multiplication, and inversion are smooth. It also proves smoothness of the
projection's actual local inverses. No smoothness or invertible differential
is assumed. The five general atlas lemmas are private supporting results.

These statements do not prove that an arbitrary *previously supplied*
smooth atlas on a target cover makes its projection a local diffeomorphism.
They construct and use the specified atlas on this source cover.
-/

noncomputable section
open scoped Manifold ContDiff
open Topology Set
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false

section VectorAtlas
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace U] (f : U → E) (hf : IsLocalHomeomorph f)

@[instance_reducible]
private def localHomeomorphChartedSpace : ChartedSpace E U where
  atlas := {((hf.localInverseAt x).symm) | x : U}
  chartAt x := (hf.localInverseAt x).symm
  mem_chart_source _x := hf.self_mem_localInverseAt_target
  chart_mem_atlas x := ⟨x, rfl⟩

omit [NormedSpace ℝ E] in
private theorem localHomeomorph_chart_apply (x : U) :
    let := localHomeomorphChartedSpace f hf
    (chartAt E x : U → E) = f :=
  hf.localInverseAt_symm x

private theorem localHomeomorph_isManifold :
    let := localHomeomorphChartedSpace f hf
    IsManifold 𝓘(ℝ, E) ∞ U := by
  let := localHomeomorphChartedSpace f hf
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  apply contDiffOn_id.congr
  intro z hz
  change (hf.localInverseAt y).symm (hf.localInverseAt x z) = z
  rw [hf.localInverseAt_symm]
  apply hf.apply_localInverseAt_of_mem
  exact hz.1.1

private theorem contMDiff_localHomeomorph :
    let := localHomeomorphChartedSpace f hf
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
  let := localHomeomorphChartedSpace f hf
  change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f
  intro x
  have he : (extChartAt 𝓘(ℝ, E) x : U → E) = f := by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, Function.id_comp] using localHomeomorph_chart_apply f hf x
  exact contMDiffAt_extChartAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun u ↦ congrFun he.symm u))

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]

private theorem contMDiffAt_localHomeomorph_iff {g : N → U} {x : N} :
    let := localHomeomorphChartedSpace f hf
    ContMDiffAt J 𝓘(ℝ, E) ∞ g x ↔
      ContinuousAt g x ∧ ContMDiffAt J 𝓘(ℝ, E) ∞ (f ∘ g) x := by
  let := localHomeomorphChartedSpace f hf
  change ContMDiffAt J 𝓘(ℝ, E) ∞ g x ↔
    ContinuousAt g x ∧ ContMDiffAt J 𝓘(ℝ, E) ∞ (f ∘ g) x
  rw [contMDiffAt_iff_target]
  have he : (extChartAt 𝓘(ℝ, E) (g x) : U → E) = f := by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, Function.id_comp] using localHomeomorph_chart_apply f hf (g x)
  rw [he]

end VectorAtlas

section Sl2Cover

variable {U : Type*} [Group U] [TopologicalSpace U]
  (q : U →* RealCoveringGroup.RealSL 2)
  (hq : IsCoveringMap (q : U → RealCoveringGroup.RealSL 2))

/-- The smooth atlas on the original total covering space consists of the local charts of the actual map sl2Coordinates composed with the covering projection.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
@[instance_reducible] def sl2CoverChartedSpace : ChartedSpace (ℝ × ℝ × ℝ) U :=
  localHomeomorphChartedSpace (sl2Coordinates ∘ q)
    (sl2Coordinates_isOpenEmbedding.isLocalHomeomorph.comp hq.isLocalHomeomorph)

/-- The pulled-back atlas makes the original total covering space a smooth real manifold.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2Cover_isManifold :
    let := sl2CoverChartedSpace q hq
    IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ U :=
  localHomeomorph_isManifold (sl2Coordinates ∘ q)
    (sl2Coordinates_isOpenEmbedding.isLocalHomeomorph.comp hq.isLocalHomeomorph)

/-- The original covering projection is smooth for the constructed pulled-back atlas.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem contMDiff_sl2CoverProjection :
    let := sl2CoverChartedSpace q hq
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ q := by
  let := sl2CoverChartedSpace q hq
  apply ContMDiff.of_comp_isOpenEmbedding sl2Coordinates_isOpenEmbedding
  exact contMDiff_localHomeomorph (sl2Coordinates ∘ q)
    (sl2Coordinates_isOpenEmbedding.isLocalHomeomorph.comp hq.isLocalHomeomorph)

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]

/-- A map into the original total covering space is smooth at a point if and only if it is continuous there and its actual projection is smooth there.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem contMDiffAt_into_sl2Cover_iff {g : N → U} {x : N} :
    let := sl2CoverChartedSpace q hq
    ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g x ↔
      ContinuousAt g x ∧ ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (q ∘ g) x := by
  let := sl2CoverChartedSpace q hq
  constructor
  · intro hg
    exact ⟨hg.continuousAt, (contMDiff_sl2CoverProjection q hq).contMDiffAt.comp x hg⟩
  · rintro ⟨hc, hs⟩
    apply (contMDiffAt_localHomeomorph_iff (sl2Coordinates ∘ q)
      (sl2Coordinates_isOpenEmbedding.isLocalHomeomorph.comp hq.isLocalHomeomorph)).mpr
    exact ⟨hc, contMDiff_sl2Coordinates.contMDiffAt.comp x hs⟩

/-- A map into the original total covering space is smooth if and only if it is continuous and its actual projection is smooth.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem contMDiff_into_sl2Cover_iff {g : N → U} :
    let := sl2CoverChartedSpace q hq
    ContMDiff J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g ↔
      Continuous g ∧ ContMDiff J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (q ∘ g) := by
  let := sl2CoverChartedSpace q hq
  constructor
  · intro hg
    exact ⟨hg.continuous, (contMDiff_sl2CoverProjection q hq).comp hg⟩
  · rintro ⟨hc, hs⟩ x
    exact (contMDiffAt_into_sl2Cover_iff q hq).mpr ⟨hc.continuousAt, hs x⟩

/-- The original covering projection is a local diffeomorphism for the constructed atlas; smooth local inverses are proved from the covering identities.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2Cover_isLocalDiffeomorph :
    let := sl2CoverChartedSpace q hq
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ q := by
  let := sl2CoverChartedSpace q hq
  change IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ q
  intro x
  let e := (hq.isLocalHomeomorph.localInverseAt x).symm
  have heq : (e : U → RealCoveringGroup.RealSL 2) = q :=
    hq.isLocalHomeomorph.localInverseAt_symm x
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · change ContMDiffOn _ _ ∞ e e.source
    rw [heq]
    exact (contMDiff_sl2CoverProjection q hq).contMDiffOn
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_into_sl2Cover_iff q hq).mpr
    refine ⟨e.symm.continuousAt hy, ?_⟩
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change q (e.symm z) = z
    rw [← heq]
    exact e.right_inv hz
  · exact hq.isLocalHomeomorph.self_mem_localInverseAt_target
  · intro y _
    exact congrFun heq.symm y

variable [IsTopologicalGroup U]

/-- The original topological covering group is a smooth Lie group for the pulled-back atlas, with its original multiplication and inversion.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2Cover_lieGroup :
    let := sl2CoverChartedSpace q hq
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ U := by
  let := sl2CoverChartedSpace q hq
  let := sl2Cover_isManifold q hq
  exact {
  contMDiff_mul := by
    apply (contMDiff_into_sl2Cover_iff q hq).mpr
    refine ⟨continuous_mul, ?_⟩
    change ContMDiff _ _ ∞ (fun p : U × U ↦ q (p.1 * p.2))
    simp only [map_mul]
    exact ((contMDiff_sl2CoverProjection q hq).comp contMDiff_fst).mul
      ((contMDiff_sl2CoverProjection q hq).comp contMDiff_snd)
  contMDiff_inv := by
    apply (contMDiff_into_sl2Cover_iff q hq).mpr
    refine ⟨continuous_inv, ?_⟩
    change ContMDiff _ _ ∞ (fun u : U ↦ q (u⁻¹))
    simp only [map_inv]
    exact (contMDiff_sl2CoverProjection q hq).inv

  }

end Sl2Cover

/-- The already constructed identity-based source rotation lift is smooth for the pulled-back atlas, since its original projection is the literal smooth matrix rotation.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem contMDiff_sl2RotationLift {U : Type*} [Group U] [TopologicalSpace U]
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    let := sl2CoverChartedSpace q.proj hq
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (sl2RotationLift q hq) := by
  let := sl2CoverChartedSpace q.proj hq
  apply (contMDiff_into_sl2Cover_iff q.proj hq).mpr
  refine ⟨(sl2RotationLift q hq).continuous, ?_⟩
  simpa only [Function.comp_def, sl2RotationLift_proj] using contMDiff_sl2Rotation

/-- The actual projection differential sends the derivative of the constructed smooth source rotation to the tangent corresponding to the standard compact matrix generator.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2RotationLift_mfderiv_proj {U : Type*} [Group U] [TopologicalSpace U]
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2)) :
    let := sl2CoverChartedSpace q.proj hq
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) q.proj 1
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2RotationLift q hq) 0 1) =
      sl2TangentLinearEquiv.symm sl2CompactGenerator := by
  let := sl2CoverChartedSpace q.proj hq
  have hgen : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) sl2Rotation 0 1 =
      sl2TangentLinearEquiv.symm sl2CompactGenerator := by
    apply sl2TangentLinearEquiv.injective
    exact sl2TangentLinearEquiv_rotation_generator.trans
      (sl2TangentLinearEquiv.apply_symm_apply _).symm
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := sl2RotationLift q hq) (g := q.proj) 0
    ((contMDiff_sl2CoverProjection q.proj hq).mdifferentiableAt (by simp))
    ((contMDiff_sl2RotationLift q hq).mdifferentiableAt (by simp)) 1
  have heq : (q.proj ∘ sl2RotationLift q hq) = sl2Rotation :=
    funext (sl2RotationLift_proj q hq)
  change @Eq (ℝ × ℝ × ℝ)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (q.proj ∘ sl2RotationLift q hq) 0 1)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) q.proj (sl2RotationLift q hq 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2RotationLift q hq) 0 1)) at hc
  rw [heq, hgen] at hc
  have hb : @Eq (ℝ × ℝ × ℝ)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) q.proj (sl2RotationLift q hq 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2RotationLift q hq) 0 1))
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) q.proj 1
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2RotationLift q hq) 0 1)) :=
    congrArg (fun u : U ↦
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) q.proj u
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (sl2RotationLift q hq) 0 1) :
          ℝ × ℝ × ℝ)) (sl2RotationLift_zero q hq)
  exact hb.symm.trans hc.symm

/-- The constructed connected rank-one quotient cover carries the atlas pulled back from the original special linear group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
instance sl2DoubleCoverChartedSpace :
    ChartedSpace (ℝ × ℝ × ℝ) (Sl2UniversalCover ⧸ sl2FourPiSubgroup) :=
  sl2CoverChartedSpace sl2DoubleCover.proj sl2DoubleCover_isCoveringMap

/-- The original quotient carrier of the connected rank-one double cover is a smooth real manifold.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
instance sl2DoubleCoverIsManifold :
    IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Sl2UniversalCover ⧸ sl2FourPiSubgroup) :=
  sl2Cover_isManifold sl2DoubleCover.proj sl2DoubleCover_isCoveringMap

/-- The already constructed group law on the connected rank-one double cover is smooth.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
instance sl2DoubleCoverLieGroup :
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Sl2UniversalCover ⧸ sl2FourPiSubgroup) :=
  sl2Cover_lieGroup sl2DoubleCover.proj sl2DoubleCover_isCoveringMap

/-- The actual projection of the constructed connected rank-one double cover is smooth.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem contMDiff_sl2DoubleCoverProjection :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2DoubleCover.proj :=
  contMDiff_sl2CoverProjection sl2DoubleCover.proj sl2DoubleCover_isCoveringMap

/-- The actual projection of the constructed connected rank-one double cover is a local diffeomorphism.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ sl2DoubleCover.proj :=
  sl2Cover_isLocalDiffeomorph sl2DoubleCover.proj sl2DoubleCover_isCoveringMap

/-- The constructed rank-one cover satisfies the existing smooth central double-cover predicate.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_isLieGroupDoubleCover :
    IsLieGroupDoubleCover (IG := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, ℝ × ℝ × ℝ))
      sl2DoubleCover :=
  ⟨sl2DoubleCover_isCoveringMap, contMDiff_sl2DoubleCoverProjection⟩

/-- The constructed rank-one cover satisfies the existing connected smooth central double-cover predicate; existence of the source cover is thus established.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_isConnectedLieGroupDoubleCover :
    IsConnectedLieGroupDoubleCover (IG := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, ℝ × ℝ × ℝ))
      sl2DoubleCover :=
  ⟨sl2DoubleCover_isLieGroupDoubleCover, inferInstance⟩

end Langlands.RealCoveringGroups
