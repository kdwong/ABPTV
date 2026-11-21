import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors

/-! # Finite kernels, compact centers, and Lie algebras of lifted Levi factors -/

noncomputable section

open LieGroups RealCoveringGroup
open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A continuous factor lift into the ambient double cover whose
projection factors through the Levi restricts to the original inverse
image of the Levi. In its pulled-back Lie structure this map is
smooth, has finite kernel, and its injective differential has the
inverse image of the base factor range as its range.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_leviFactor_lift_in_covering_preimage
    {E J T G V H U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Group G] [TopologicalSpace G] [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup (Chart E) ∞ H]
    [Group U] [TopologicalSpace U] [ChartedSpace J U] [LieGroup (Chart J) ∞ U]
    (C : AlgebraicDoubleCover G V) (hC : IsCoveringMap (C.proj : V → G))
    (L : Subgroup G) [ChartedSpace T L] [LieGroup (Chart T) ∞ L]
    (f : H →* L) (hf : ContMDiff (Chart E) (Chart T) ∞ f) [Finite f.ker]
    (p : U →* H) [Finite p.ker] (hp : IsLocalDiffeomorph (Chart J) (Chart E) ∞ p)
    (g : U →* V) (hg : Continuous g)
    (hcomm : C.proj.comp g = L.subtype.comp (f.comp p)) :
    letI : ChartedSpace T (C.preimage L) := coverPreimageChartedSpace (V := T) C L hC
    letI : LieGroup (Chart T) ∞ (C.preimage L) := coverPreimage_lieGroup (V := T) C L hC
    let q : C.preimage L →* L := C.proj.subgroupComap L
    let df := homLieDifferential (I := Chart E) (J := Chart T) f
    Function.Injective df →
    ∃ F : U →* C.preimage L, ContMDiff (Chart J) (Chart T) ∞ F ∧
      (C.preimage L).subtype.comp F = g ∧ q.comp F = f.comp p ∧ Finite F.ker ∧
      Function.Injective (homLieDifferential (I := Chart J) (J := Chart T) F) ∧
      (homLieDifferential (I := Chart J) (J := Chart T) F).toLinearMap.range = df.toLinearMap.range.comap
        (homLieDifferential (I := Chart T) (J := Chart T) q).toLinearMap := by
  dsimp only
  let : ChartedSpace T (C.preimage L) := coverPreimageChartedSpace (V := T) C L hC
  let : LieGroup (Chart T) ∞ (C.preimage L) := coverPreimage_lieGroup (V := T) C L hC
  let q : C.preimage L →* L := C.proj.subgroupComap L
  intro hdf
  have hvalue (x : U) : C.proj (g x) = (f (p x) : G) := DFunLike.congr_fun hcomm x
  have hmem (x : U) : g x ∈ C.preimage L := by
    change C.proj (g x) ∈ L
    rw [hvalue]
    exact (f (p x)).property
  let F := g.codRestrict (C.preimage L) hmem
  have hq : IsLocalDiffeomorph (Chart T) (Chart T) ∞ (q : C.preimage L → L) :=
    coverPreimage_proj_isLocalDiffeomorph (V := T) C L hC
  have hFcomm : q.comp F = f.comp p := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact hvalue x
  have hF : ContMDiff (Chart J) (Chart T) ∞ F := by
    apply contMDiff_of_comp_localDiffeomorph hq (hg.subtype_mk _)
    change ContMDiff (Chart J) (Chart T) ∞ (q.comp F)
    rw [hFcomm]
    exact hf.comp hp.contMDiff
  have hdp : Function.Bijective (homLieDifferential (I := Chart J) (J := Chart E) p) :=
    ((hp (1 : U)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hdq : Function.Injective (homLieDifferential (I := Chart T) (J := Chart T) q) :=
    ((hq (1 : C.preimage L)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdF := homLieDifferential_injective_and_range_of_factor_lift
    p q f F hp.contMDiff hq.contMDiff hf hF hFcomm hdp hdq hdf
  exact ⟨F, hF, rfl, hFcomm, finite_ker_of_factor_lift p q f F hFcomm, hdF⟩

set_option backward.isDefEq.respectTransparency false in
/-- The identity component of the original pullback of the double cover
projects onto the connected simple factor by a covering homomorphism
whose kernel is contained in the original two-element kernel.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem connectedComponent_doubleCoverPullback_projection
    {E G V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace E H] [ConnectedSpace H]
    (C : AlgebraicDoubleCover G V) (hC : IsTopologicalDoubleCover C)
    (f : H →* G) (hf : Continuous f) :
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let p := (doubleCoverPullback C f).proj.comp R.subtype
    IsCoveringMap (p : R → H) ∧ Function.Surjective p ∧ Finite p.ker := by
  intro R p
  let D := doubleCoverPullback C f
  have hD := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  let : ChartedSpace E (doubleCoverPullbackSubgroup C f) :=
    localHomeomorphPullbackChartedSpace (V := E) hD.isLocalHomeomorph
  let : LocallyConnectedSpace (doubleCoverPullbackSubgroup C f) :=
    ChartedSpace.locallyConnectedSpace E (doubleCoverPullbackSubgroup C f)
  have hR : IsOpen (R : Set (doubleCoverPullbackSubgroup C f)) := isOpen_connectedComponent
  have hl : IsLocalHomeomorph (p : R → H) :=
    hD.isLocalHomeomorph.comp hR.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hRangeOpen : IsOpen (p.range : Set H) := by
    change IsOpen (Set.range p)
    rw [← Set.image_univ]
    exact hl.isOpenMap _ isOpen_univ
  have hRange := (show IsClopen (p.range : Set H) from
    ⟨p.range.isClosed_of_isOpen hRangeOpen, hRangeOpen⟩).eq_univ ⟨1, p.range.one_mem⟩
  have hsurj : Function.Surjective p := fun x ↦
    show x ∈ (p.range : Set H) from hRange.symm ▸ Set.mem_univ x
  have hDfin : Finite D.proj.ker := proj_ker_finite D
  let j : p.ker → D.proj.ker := fun x ↦ ⟨((x : R) : doubleCoverPullbackSubgroup C f), x.property⟩
  have hfin : Finite p.ker := Finite.of_injective j
    (fun x y h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : D.proj.ker ↦ (z : doubleCoverPullbackSubgroup C f)) h)))
  exact ⟨isCoveringMap_hom_of_isLocalHomeomorph p hl hsurj, hsurj, hfin⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The second projection of the connected pullback gives the chosen
factor map into the covering Levi. The original restricted projection
onto the base factor and this chosen map differentiate to the
prescribed inverse-image range. Centrality of the base map's kernel
and containment of the base center in its finite compact Cartan give
the finite lifted kernel and the finite center in the lifted compact
subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_connected_leviFactor_lift
    {E T G V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H]
    [ChartedSpace E H] [LieGroup (Chart E) ∞ H]
    (C : AlgebraicDoubleCover G V) (hC : IsTopologicalDoubleCover C)
    (L : Subgroup G) [ChartedSpace T L] [LieGroup (Chart T) ∞ L]
    (f : H →* L) (hf : ContMDiff (Chart E) (Chart T) ∞ f)
    (hfker : f.ker ≤ Subgroup.center H)
    (M K : Subgroup H) [Finite M] (hZ : Subgroup.center H ≤ M) (hMK : M ≤ K)
    (hdf : Function.Injective (homLieDifferential (I := Chart E) (J := Chart T) f)) :
    let f₀ := L.subtype.comp f
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f₀)
    let p := (doubleCoverPullback C f₀).proj.comp R.subtype
    let g := (doubleCoverPullbackToTotal C f₀).comp R.subtype
    ∃ hp : IsCoveringMap (p : R → H),
      letI : ChartedSpace E R := localHomeomorphPullbackChartedSpace (V := E) hp.isLocalHomeomorph
      letI : LieGroup (Chart E) ∞ R :=
        localHomeomorphPullback_lieGroup (V := E) p hp.isLocalHomeomorph
      letI : ChartedSpace T (C.preimage L) := coverPreimageChartedSpace (V := T) C L hC
      letI : LieGroup (Chart T) ∞ (C.preimage L) := coverPreimage_lieGroup (V := T) C L hC
      let q : C.preimage L →* L := C.proj.subgroupComap L
      ConnectedSpace R ∧ Function.Surjective p ∧ Finite p.ker ∧
      Finite (Subgroup.center R) ∧ Subgroup.center R ≤ K.comap p ∧
      IsLocalDiffeomorph (Chart E) (Chart E) ∞ p ∧
      ∃ F : R →* C.preimage L, ContMDiff (Chart E) (Chart T) ∞ F ∧
        (C.preimage L).subtype.comp F = g ∧ q.comp F = f.comp p ∧ Finite F.ker ∧
        Function.Injective (homLieDifferential (I := Chart E) (J := Chart T) F) ∧
        (homLieDifferential (I := Chart E) (J := Chart T) F).toLinearMap.range =
          (homLieDifferential (I := Chart E) (J := Chart T) f).toLinearMap.range.comap
            (homLieDifferential (I := Chart T) (J := Chart T) q).toLinearMap := by
  intro f₀ R p g
  have hf₀ : Continuous f₀ := continuous_subtype_val.comp hf.continuous
  obtain ⟨hp, hps, hpf⟩ := connectedComponent_doubleCoverPullback_projection (E := E) C hC f₀ hf₀
  let : Finite p.ker := hpf
  let : Finite (Subgroup.center H) := Finite.of_injective (Subgroup.inclusion hZ)
    (Subgroup.inclusion_injective hZ)
  let : Finite f.ker := Finite.of_injective (Subgroup.inclusion hfker)
    (Subgroup.inclusion_injective hfker)
  have hZf : Finite (Subgroup.center R) := finite_center_of_surjective_finite_ker p hps
  have hZK : Subgroup.center R ≤ K.comap p := by
    intro x hx
    change p x ∈ K
    apply hMK
    apply hZ
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := hps y
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hx) z]
  refine ⟨hp, ?_⟩
  let : ChartedSpace E R := localHomeomorphPullbackChartedSpace (V := E) hp.isLocalHomeomorph
  let : LieGroup (Chart E) ∞ R :=
    localHomeomorphPullback_lieGroup (V := E) p hp.isLocalHomeomorph
  have hpd : IsLocalDiffeomorph (Chart E) (Chart E) ∞ p :=
    localHomeomorphPullback_isLocalDiffeomorph (V := E) hp.isLocalHomeomorph
  have hg : Continuous g := (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
  have hcomm : C.proj.comp g = L.subtype.comp (f.comp p) := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun (doubleCoverPullback_commutes C f₀) (x : doubleCoverPullbackSubgroup C f₀)
  have hRc : ConnectedSpace R := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact ⟨hRc, hps, hpf, hZf, hZK, hpd, exists_leviFactor_lift_in_covering_preimage C hC L f hf p hpd g hg
    hcomm hdf⟩

end Langlands.RealCoveringGroups
