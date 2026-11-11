import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection

/-!
# Finitely many components of the original Borel inverse image

The original finite covering kernel makes the actual finite Cartan
inverse image finite. The existing original lifted retraction has a
connected kernel, the continuous image of its original kernel section.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The full inverse image of an original finite subgroup is finite
when the original homomorphism kernel is finite.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_subgroup_comap_of_finite_kernel
    {E G : Type*} [Group E] [Group G] (p : E →* G) [Finite p.ker]
    (M : Subgroup G) [Finite M] : Finite (M.comap p) := by
  classical
  let N := M.comap p
  let q : N →* M := p.subgroupComap M
  let k : q.ker → p.ker := fun x ↦ ⟨((x : N) : E), by
    have h := congrArg (fun z : M ↦ (z : G)) x.property
    exact h⟩
  have hki : Function.Injective k := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : p.ker ↦ (z : E)) h
  let : Finite q.ker := Finite.of_injective k hki
  have hrep (y : q.range) : ∃ x : N, q.rangeRestrict x = y :=
    q.rangeRestrict_surjective y
  let r (y : q.range) : N := (hrep y).choose
  have hr (y : q.range) : q (r y) = (y : M) :=
    congrArg Subtype.val (hrep y).choose_spec
  let f : q.range × q.ker → N := fun z ↦ r z.1 * (z.2 : N)
  have hsurj : Function.Surjective f := by
    intro x
    let y := q.rangeRestrict x
    let z : q.ker := ⟨(r y)⁻¹ * x, by
      change q ((r y)⁻¹ * x) = 1
      rw [map_mul, map_inv, hr]
      change (q x)⁻¹ * q x = 1
      exact inv_mul_cancel (q x)⟩
    refine ⟨(y, z), ?_⟩
    change r y * ((r y)⁻¹ * x) = x
    exact mul_inv_cancel_left (r y) x
  exact Finite.of_surjective f hsurj

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The full original Borel inverse image has finitely many connected
components. Its lifted Cartan target is finite and its lifted kernel
connected, both derived from the original covering and retraction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_components_original_borel_preimage
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) [Finite p.ker]
    (B M : Subgroup G) [Finite M] (hMB : M ≤ B)
    (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    Finite ((B.comap p) ⧸ Subgroup.connectedComponentOfOne (B.comap p)) := by
  let M₀ := M.subgroupOf B
  let eM : M₀ ≃* M := Subgroup.subgroupOfEquivOfLe hMB
  let : Finite M₀ := Finite.of_injective eM eM.injective
  let m₀ : B →* M₀ := eM.symm.toMonoidHom.comp m
  have hker : m₀.ker = m.ker :=
    MonoidHom.ker_comp_of_injective m eM.symm.toMonoidHom eM.symm.injective
  let : SimplyConnectedSpace m₀.ker := by rw [hker]; infer_instance
  let : LocallyPathConnectedSpace m₀.ker := by rw [hker]; infer_instance
  have heM : Continuous eM.symm :=
    ((show Continuous (fun x : M ↦ (x : G)) from continuous_subtype_val).subtype_mk
      (fun x ↦ hMB x.property)).subtype_mk _
  have hm₀ : Continuous m₀ := heM.comp hm
  have hret₀ (x : M₀) : m₀ (x : B) = x := by
    apply eM.injective
    change eM (eM.symm (m (x : B))) = eM x
    rw [eM.apply_symm_apply]
    exact hret (eM x)
  let q := p.subgroupComap B
  have hq : IsCoveringMap (q : B.comap p → B) := hp.restrictPreimage (B : Set G)
  let k : q.ker → p.ker := fun x ↦ ⟨((x : B.comap p) : E), by
    exact congrArg (fun z : B ↦ (z : G)) x.property⟩
  have hki : Function.Injective k := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : p.ker ↦ (z : E)) h
  let : Finite q.ker := Finite.of_injective k hki
  let : Finite (M₀.comap q) := finite_subgroup_comap_of_finite_kernel q M₀
  obtain ⟨s, r, hs, hps, hr, hcomm, hfix, hrker, hnormal⟩ :=
    exists_covering_finiteCartan_projection q hq M₀ m₀ hm₀ hret₀
  let f : m₀.ker → r.ker := fun x ↦ ⟨s x, by
    rw [hrker]
    exact ⟨x, rfl⟩⟩
  have hf : Continuous f := hs.subtype_mk _
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ : (y : B.comap p) ∈ s.range := hrker ▸ y.property
    exact ⟨x, Subtype.ext hx⟩
  let : ConnectedSpace r.ker := hfs.connectedSpace hf
  exact finite_components_of_finite_character_connected_kernel r

end Langlands.RealCoveringGroups
