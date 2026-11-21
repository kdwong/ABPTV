import LanglandsLean.RepresentationTheory.RealCoveringGroups.InducingKernelTopology

/-!
# The original Cartan retraction on the identity component

The restricted projection has the same original kernel, identified by
the ambient inclusions. Its simple connectedness and local path
connectedness are conclusions for the restricted original projection.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

/-- A Cartan retraction with connected kernel preserves the ambient
identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem cartanRetraction_mem_identityComponent_of_connected_kernel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B M : Subgroup G) (hMB : M ≤ B) (m : B →* M)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [ConnectedSpace m.ker] (b : B) (hb : (b : G) ∈ Subgroup.connectedComponentOfOne G) :
    (m b : G) ∈ Subgroup.connectedComponentOfOne G := by
  let t : m.ker := ⟨b * (Subgroup.inclusion hMB (m b))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hret, mul_inv_cancel]⟩
  have ht : t ∈ connectedComponent (1 : m.ker) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have hc : Continuous (fun x : m.ker ↦ ((x : B) : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have htG : ((t : B) : G) ∈ Subgroup.connectedComponentOfOne G := by
    change ((t : B) : G) ∈ connectedComponent (1 : G)
    simpa only [Subgroup.coe_one] using hc.mapsTo_connectedComponent (1 : m.ker) ht
  have hprod : ((t : B) : G) * (m b : G) = (b : G) := by
    change (b : G) * (m b : G)⁻¹ * (m b : G) = (b : G)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [eq_inv_mul_iff_mul_eq.mpr hprod]
  exact (Subgroup.connectedComponentOfOne G).mul_mem
    ((Subgroup.connectedComponentOfOne G).inv_mem htG) hb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Restriction of the original retraction to the identity component
retains its original kernel and its two required topological properties.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_componentCartan_projection_with_kernel_topology
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B M : Subgroup G) (hMB : M ≤ B) (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    (hmcomp : ∀ b : B, (b : G) ∈ Subgroup.connectedComponentOfOne G →
      (m b : G) ∈ Subgroup.connectedComponentOfOne G)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    let S := Subgroup.connectedComponentOfOne G
    let D := B.comap S.subtype
    let M₀ := M.comap S.subtype
    let j := S.subtype.subgroupComap B
    ∃ (m₀ : D →* M₀) (e : m₀.ker ≃ₜ m.ker),
      Continuous m₀ ∧
      (∀ b : D, (((m₀ b : M₀) : S) : G) = (m (j b) : G)) ∧
      (∀ x : M₀, m₀ (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x) ∧
      (∀ x : m₀.ker, ((e x : m.ker) : B) = j (x : D)) ∧
      SimplyConnectedSpace m₀.ker ∧ LocallyPathConnectedSpace m₀.ker := by
  dsimp only
  let S := Subgroup.connectedComponentOfOne G
  let D := B.comap S.subtype
  let M₀ := M.comap S.subtype
  let j := S.subtype.subgroupComap B
  let m₀ : D →* M₀ := {
    toFun := fun b ↦ ⟨⟨(m (j b) : G), hmcomp (j b) b.val.property⟩, (m (j b)).property⟩
    map_one' := by apply Subtype.ext; apply Subtype.ext; simp
    map_mul' := fun x y ↦ by apply Subtype.ext; apply Subtype.ext; simp }
  have hkercomp (x : m.ker) : ((x : B) : G) ∈ S := by
    have hc : Continuous (fun y : m.ker ↦ ((y : B) : G)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hx : x ∈ connectedComponent (1 : m.ker) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    change ((x : B) : G) ∈ connectedComponent (1 : G)
    simpa only [Subgroup.coe_one] using hc.mapsTo_connectedComponent (1 : m.ker) hx
  let f (x : m₀.ker) : m.ker := ⟨j (x : D), by
    apply Subtype.ext
    exact congrArg (fun z : M₀ ↦ (((z : S) : G))) x.property⟩
  let g (x : m.ker) : m₀.ker :=
    ⟨⟨⟨((x : B) : G), hkercomp x⟩, (x : B).property⟩, by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : M ↦ (z : G)) x.property⟩
  let e : m₀.ker ≃ₜ m.ker := {
    toFun := f
    invFun := g
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun :=
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).comp
        continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      ((((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _) }
  have hm₀ : Continuous m₀ :=
    (((hm.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_val).subtype_mk _).subtype_mk _
  refine ⟨m₀, e, hm₀, fun _ ↦ rfl, ?_, fun _ ↦ rfl,
    e.toHomotopyEquiv.simplyConnectedSpace, e.isOpenEmbedding.locallyPathConnectedSpace⟩
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun y : M ↦ (y : G))
    (hret ⟨(((x : M₀) : S) : G), x.property⟩)

end Langlands.RealCoveringGroups
