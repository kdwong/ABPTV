import LieGroups.HomomorphismLieAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The differential image in a prescribed subgroup Lie structure

The original closed embedding identifies its source with its point-image
subgroup. Automatic smoothness in both directions preserves the image
of its actual inclusion differential for every compatible prescribed
finite-dimensional Lie-group structure on that subgroup.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A prescribed compatible Lie-group structure on the original point-image
subgroup has a smooth inclusion and the same differential image as the
original smooth closed embedding.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem smooth_range_subtype_and_mfderiv_range
    {EU HU U EG HG G EB HB : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HU] [TopologicalSpace HG] [TopologicalSpace HB]
    {IU : ModelWithCorners ℝ EU HU} {IG : ModelWithCorners ℝ EG HG}
    (IB : ModelWithCorners ℝ EB HB)
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace HU U] [LieGroup IU ∞ U]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (i : U →* G) (hi : IsClosedEmbedding i) (hs : ContMDiff IU IG ∞ i)
    [ChartedSpace HB i.range] [LieGroup IB ∞ i.range] :
    ContMDiff IB IG ∞ i.range.subtype ∧
      (mfderiv IB IG i.range.subtype 1).toLinearMap.range =
        (mfderiv IU IG i 1).toLinearMap.range := by
  let : CompleteSpace EU := FiniteDimensional.complete ℝ EU
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let e : i.range ≃* U := (MonoidHom.ofInjective hi.injective).symm
  let h : U ≃ₜ i.range :=
    (MonoidHom.ofInjective hi.injective).toEquiv.toHomeomorphOfIsInducing
      (hi.toIsEmbedding.codRestrict (i.range : Set G) (fun x ↦ ⟨x, rfl⟩)).isInducing
  have hec : Continuous e := h.symm.continuous
  have heic : Continuous e.symm := h.continuous
  have hes : ContMDiff IB IU ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom hec
  have heis : ContMDiff IU IB ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMonoidHom heic
  have heq : i.comp e.toMonoidHom = i.range.subtype := by
    apply MonoidHom.ext
    exact MonoidHom.apply_ofInjective_symm hi.injective
  have hsub : ContMDiff IB IG ∞ i.range.subtype := by
    rw [← heq]
    exact hs.comp hes
  refine ⟨hsub, ?_⟩
  have hd := LieGroups.homLieDifferential_comp (I := IB) (J := IU) (L := IG)
    e.toMonoidHom i hes hs
  rw [heq] at hd
  have hsurj : Function.Surjective
      (LieGroups.homLieDifferential (I := IB) (J := IU) e.toMonoidHom) :=
    (LieGroups.equivLieEquiv e hes heis).surjective
  change (LieGroups.homLieDifferential (I := IB) (J := IG) i.range.subtype).toLinearMap.range =
    (LieGroups.homLieDifferential (I := IU) (J := IG) i).toLinearMap.range
  ext X
  constructor
  · rintro ⟨v, hv⟩
    rw [hd] at hv
    exact ⟨LieGroups.homLieDifferential (I := IB) (J := IU) e.toMonoidHom v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hsurj v
    refine ⟨w, ?_⟩
    rw [hd]
    change LieGroups.homLieDifferential (I := IU) (J := IG) i
      (LieGroups.homLieDifferential (I := IB) (J := IU) e.toMonoidHom w) = X
    rw [hw]
    exact hv


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Identifying the range of a smooth closed embedding with a prescribed subgroup preserves smoothness and the differential image. -/
theorem smooth_subgroup_subtype_and_mfderiv_range
    {EU HU U EG HG G EB HB : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HU] [TopologicalSpace HG] [TopologicalSpace HB]
    {IU : ModelWithCorners ℝ EU HU} {IG : ModelWithCorners ℝ EG HG}
    (IB : ModelWithCorners ℝ EB HB)
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace HU U] [LieGroup IU ∞ U]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (i : U →* G) (hi : IsClosedEmbedding i) (hs : ContMDiff IU IG ∞ i)
    (B : Subgroup G) (hB : i.range = B)
    [ChartedSpace HB B] [LieGroup IB ∞ B] :
    ContMDiff IB IG ∞ B.subtype ∧
      (mfderiv IB IG B.subtype 1).toLinearMap.range =
        (mfderiv IU IG i 1).toLinearMap.range := by
  subst B
  exact smooth_range_subtype_and_mfderiv_range IB i hi hs

end Langlands.RealCoveringGroups
