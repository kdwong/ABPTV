import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # The Lie group structure transported to a compact image -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A continuous group isomorphism from a compact Lie group to a
Hausdorff group transports the Lie group structure to that group and
is smooth in both directions for the transported charts.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_lieGroup_chartedSpace_of_compact_mulEquiv
    {E H K L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [CompactSpace K]
    [ChartedSpace H K] [LieGroup I ∞ K] [Group L] [TopologicalSpace L] [T2Space L]
    (e : K ≃* L) (he : Continuous e) :
    ∃ c : ChartedSpace H L, letI := c
      LieGroup I ∞ L ∧ ContMDiff I I ∞ e ∧ ContMDiff I I ∞ e.symm := by
  let h := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  let c : ChartedSpace H L :=
    { atlas := (h.symm.transOpenPartialHomeomorph) '' atlas H K
      chartAt := fun y ↦ h.symm.transOpenPartialHomeomorph (chartAt H (h.symm y))
      mem_chart_source := fun y ↦ mem_chart_source H (h.symm y)
      chart_mem_atlas := fun y ↦ ⟨_, chart_mem_atlas H (h.symm y), rfl⟩ }
  let := c
  have hM : IsManifold I ∞ L := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have hcancel : h.toOpenPartialHomeomorph.trans h.symm.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl K := by
      rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.self_trans_symm,
        Homeomorph.refl_toOpenPartialHomeomorph]
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, Homeomorph.symm_symm,
      OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc h.toOpenPartialHomeomorph _ _,
      hcancel, OpenPartialHomeomorph.refl_trans]
    exact (contDiffGroupoid ∞ I).compatible ha hb
  let := hM
  have hchart (y : L) :
      ⇑(extChartAt I y) = (extChartAt I (h.symm y)) ∘ h.symm := rfl
  have hchartInv (y : L) :
      ⇑(extChartAt I y).symm = h ∘ (extChartAt I (h.symm y)).symm := rfl
  have hs : ContMDiff I I ∞ h := by
    intro x
    refine contMDiffAt_iff.mpr ⟨h.continuous.continuousAt, ?_⟩
    have hid := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := ∞) (x := x))).2
    simpa only [hchart, Function.comp_def, h.symm_apply_apply, id] using hid
  have hsi : ContMDiff I I ∞ h.symm := by
    intro y
    refine contMDiffAt_iff.mpr ⟨h.symm.continuous.continuousAt, ?_⟩
    have hid := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := ∞) (x := h.symm y))).2
    simpa only [hchart, hchartInv, Function.comp_def, h.symm_apply_apply, id] using hid
  have hL : LieGroup I ∞ L := by
    refine { toIsManifold := hM, contMDiff_mul := ?_, contMDiff_inv := ?_ }
    · have hp : ContMDiff (I.prod I) (I.prod I) ∞
          (fun p : L × L ↦ (h.symm p.1, h.symm p.2)) :=
        (hsi.comp contMDiff_fst).prodMk (hsi.comp contMDiff_snd)
      have hm := (contMDiff_mul (I := I) (G := K) (n := ∞)).comp hp
      apply (hs.comp hm).congr
      intro p
      change p.1 * p.2 = e (e.symm p.1 * e.symm p.2)
      simp
    · have hi := (contMDiff_inv (I := I) (G := K) (n := ∞)).comp hsi
      apply (hs.comp hi).congr
      intro y
      change y⁻¹ = e (e.symm y)⁻¹
      simp
  exact ⟨c, hL, hs, hsi⟩

set_option backward.isDefEq.respectTransparency false in
/-- A surjective local diffeomorphism with central kernel on a compact
Lie group transports to the literal image of a continuous injective
homomorphism into a Hausdorff group.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_compactProjection_on_range
    {E H K F Y L G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [CompactSpace K]
    [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {J : ModelWithCorners ℝ F Y} [Group L] [TopologicalSpace L] [ChartedSpace Y L]
    [Group G] [TopologicalSpace G] [T2Space G]
    (j : K →* G) (hj : Continuous j) (hji : Function.Injective j)
    (c : K →* L) (hc : Function.Surjective c) (hd : IsLocalDiffeomorph I J ∞ c)
    (hz : c.ker ≤ Subgroup.center K) :
    let K' := j.range
    ∃ s : ChartedSpace H K', letI := s
      LieGroup I ∞ K' ∧ CompactSpace K' ∧
      ∃ (e : K ≃* K') (c' : K' →* L),
        (∀ k, (e k).val = j k) ∧ ContMDiff I I ∞ e ∧ ContMDiff I I ∞ e.symm ∧
        (∀ k, c' (e k) = c k) ∧ Function.Surjective c' ∧
        IsLocalDiffeomorph I J ∞ c' ∧ c'.ker ≤ Subgroup.center K' := by
  intro K'
  let e : K ≃* K' := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ hji (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  have he : Continuous e := hj.subtype_mk _
  obtain ⟨s, hl, hse, hsi⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv
    (I := I) e he
  let := s
  let := hl
  let u : K ≃ₘ⟮I, I⟯ K' :=
    { e.toEquiv with contMDiff_toFun := hse, contMDiff_invFun := hsi }
  let c' := c.comp e.symm.toMonoidHom
  have hd' : IsLocalDiffeomorph I J ∞ c' := by
    intro x
    exact IsLocalDiffeomorphAt.comp (K := J) (P := L)
      (hf := u.symm.isLocalDiffeomorph x) (hg := hd (e.symm x))
  refine ⟨s, hl, e.surjective.compactSpace he, e, c', fun _ ↦ rfl, hse, hsi,
    fun k ↦ congrArg c (e.symm_apply_apply k), hc.comp e.symm.surjective, hd', ?_⟩
  intro x hx
  have h := hz (show e.symm x ∈ c.ker from hx)
  rw [Subgroup.mem_center_iff] at h ⊢
  intro y
  apply e.symm.injective
  simpa only [map_mul] using h (e.symm y)

end Langlands.RealCoveringGroups
