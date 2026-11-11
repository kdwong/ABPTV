import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringFiniteCartanProjection

/-!
# The original inducing and Cartan inverse images

The lifted retraction is returned on the original inverse-image inducing
and compact Cartan subgroups. Nested subgroup identifications are used
only in the proof and preserve the original ambient values and topology.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original inducing retraction lifts to the original inverse-image
Cartan subgroup, with its original inclusion and commuting projection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_preimage_inducing_cartan_projection
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (B M : Subgroup G) (hMB : M ≤ B) (m : B →* M) (hm : Continuous m)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker] :
    ∃ mhat : B.comap p →* M.comap p,
      Continuous mhat ∧
      (∀ b, p.subgroupComap M (mhat b) = m (p.subgroupComap B b)) ∧
      ∀ x : M.comap p, mhat (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = x := by
  let M₀ := M.subgroupOf B
  let eM : M₀ ≃* M := Subgroup.subgroupOfEquivOfLe hMB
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
  obtain ⟨_, r, _, _, hr, hcomm, hfix, _⟩ :=
    exists_covering_finiteCartan_projection (p.subgroupComap B)
      (hp.restrictPreimage (B : Set G)) M₀ m₀ hm₀ hret₀
  let e : M₀.comap (p.subgroupComap B) ≃* M.comap p := {
    toFun := fun x ↦ ⟨(x.val : E), x.property⟩
    invFun := fun x ↦ ⟨⟨(x : E), hMB x.property⟩, x.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let mhat : B.comap p →* M.comap p := e.toMonoidHom.comp r
  refine ⟨mhat, he.comp hr, ?_, ?_⟩
  · intro b
    have h := congrArg eM (hcomm b)
    exact h.trans (eM.apply_symm_apply (m (p.subgroupComap B b)))
  · intro x
    have h := hfix (e.symm x)
    change r (Subgroup.inclusion (Subgroup.comap_mono hMB) x) = e.symm x at h
    change e (r (Subgroup.inclusion (Subgroup.comap_mono hMB) x)) = x
    rw [h, e.apply_symm_apply]

end Langlands.RealCoveringGroups
