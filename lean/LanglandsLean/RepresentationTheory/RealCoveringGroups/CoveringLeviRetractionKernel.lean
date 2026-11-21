import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-!
# The kernel of the original covering Levi retraction
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The original covering projection restricts to a homeomorphism
between the kernels of compatible Levi retractions.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_homeomorph_coveringLeviRetraction_kernel
    {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hC : IsCoveringMap (C.proj : E → G))
    (P L : Subgroup G) (hLP : L ≤ P) (r : P →* L) (R : C.preimage P →* C.preimage L)
    (hR : Continuous R)
    (hret : ∀ l : C.preimage L, R (Subgroup.inclusion (Subgroup.comap_mono hLP) l) = l)
    (hcomm : ∀ x : C.preimage P, C.proj (R x : E) = (r (C.proj.subgroupComap P x) : G)) :
    ∃ e : R.ker ≃ₜ r.ker,
      ∀ x, (e x : P) = C.proj.subgroupComap P (x : C.preimage P) := by
  let q := C.proj.subgroupComap P
  let i := Subgroup.inclusion (Subgroup.comap_mono (f := C.proj) hLP)
  have hmap (x : R.ker) : q (x : C.preimage P) ∈ r.ker := by
    have h := hcomm (x : C.preimage P)
    rw [show R (x : C.preimage P) = 1 from x.property, Subgroup.coe_one, map_one] at h
    exact Subtype.ext h.symm
  let t := (q.comp R.ker.subtype).codRestrict r.ker hmap
  have hti : Function.Injective t := by
    apply (MonoidHom.ker_eq_bot_iff t).mp
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hq : q (x : C.preimage P) = 1 :=
      congrArg (fun z : r.ker ↦ (z : P)) (show t x = 1 from hx)
    have hbase : C.proj ((x : C.preimage P) : E) = 1 :=
      congrArg (fun z : P ↦ (z : G)) hq
    let l : C.preimage L := ⟨((x : C.preimage P) : E), by
      change C.proj ((x : C.preimage P) : E) ∈ L
      rw [hbase]
      exact L.one_mem⟩
    have hi : i l = (x : C.preimage P) := Subtype.ext rfl
    have hl : l = 1 := (hret l).symm.trans (hi.symm ▸ x.property)
    apply Subtype.ext
    change (x : C.preimage P) = 1
    rw [← hi, hl, map_one]
  have hts : Function.Surjective t := by
    intro x
    obtain ⟨y, hy⟩ := preimage_proj_surjective C P (x : P)
    change q y = (x : P) at hy
    let z := i (R y)
    have hz : q z = 1 := by
      apply Subtype.ext
      change C.proj (R y : E) = 1
      rw [hcomm y, show C.proj.subgroupComap P y = (x : P) from hy,
        show r (x : P) = 1 from x.property, Subgroup.coe_one]
    have hmem : y * z⁻¹ ∈ R.ker := by
      change R (y * z⁻¹) = 1
      rw [map_mul, map_inv, show R z = R y from hret (R y), mul_inv_cancel]
    refine ⟨⟨y * z⁻¹, hmem⟩, Subtype.ext ?_⟩
    change q (y * z⁻¹) = (x : P)
    rw [map_mul, map_inv, hz, inv_one, mul_one, hy]
  have hq : IsCoveringMap (q : C.preimage P → P) := preimage_proj_isCoveringMap C P hC
  have htcont : Continuous t := (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosed (R.ker : Set (C.preimage P)) := isClosed_singleton.preimage hR
  have hqclosed : IsClosedMap (q : C.preimage P → P) :=
    (proj_isProperMap (preimageCover C P) hq).isClosedMap
  have htclosed : IsClosedMap t :=
    (hqclosed.comp hclosed.isClosedEmbedding_subtypeVal.isClosedMap).codRestrict hmap
  let e := (Equiv.ofBijective t ⟨hti, hts⟩).toHomeomorphOfContinuousClosed htcont htclosed
  exact ⟨e, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
