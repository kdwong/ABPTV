import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanImageTransport

/-!
# The nested compact subgroup of the original Cartan cover

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
Restricting the original cover first to the image of an injective torus
inclusion, transporting its base, and then restricting to a subgroup gives
the same original total subgroup as restricting directly to its ambient image.
The comparison forgets only nested subtype proofs and preserves projection.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {H G E : Type*} [Group H] [Group G] [Group E]

/-- The nested inverse-image subgroup in torus coordinates is canonically
isomorphic to the direct original inverse image, by the identity on ambient
covering-group elements.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem exists_nested_preimage_equiv
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (j : H →* G) (hj : Function.Injective j) (M : Subgroup H) :
    let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
    ∃ e : CT.preimage M ≃* C.preimage (M.map j),
      ∀ x, (e x : E) = ((x : C.preimage j.range) : E) := by
  let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
  have hproj (x : C.preimage j.range) : j (CT.proj x) = C.proj x :=
    MonoidHom.apply_ofInjective_symm hj ((C.proj.subgroupComap j.range) x)
  let F : CT.preimage M →* C.preimage (M.map j) := {
    toFun := fun x ↦ ⟨((x : C.preimage j.range) : E),
      ⟨CT.proj x, x.property, hproj x⟩⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : C.preimage (M.map j) ↦ (z : E)) h
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨m, hm, hmz⟩ := z.property
    let zA : C.preimage j.range := ⟨z, ⟨m, hmz⟩⟩
    have hzM : CT.proj zA ∈ M := by
      have he : CT.proj zA = m := hj ((hproj zA).trans hmz.symm)
      rw [he]
      exact hm
    exact ⟨⟨zA, hzM⟩, rfl⟩
  exact ⟨MulEquiv.ofBijective F ⟨hi, hs⟩, fun _ ↦ rfl⟩

private theorem map_center_eq_of_projection_equiv
    {D F : Type*} [Group D] [Group F] (e : D ≃* F)
    (p : D →* G) (q : F →* G) (he : ∀ x, q (e x) = p x) :
    (Subgroup.center D).map p = (Subgroup.center F).map q := by
  have hc (x : D) : x ∈ Subgroup.center D ↔ e x ∈ Subgroup.center F := by
    rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro h y
      obtain ⟨z, rfl⟩ := e.surjective y
      simpa only [map_mul] using congrArg e (h z)
    · intro h y
      apply e.injective
      simpa only [map_mul] using h (e y)
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, (hc x).mp hx, he x⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (hc x).mpr hy, (he x).symm⟩

/-- Projected centres agree in the original ambient group for the nested
compact restriction and the direct inverse image of its ambient subgroup.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem map_center_nested_preimage_eq
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (j : H →* G) (hj : Function.Injective j) (M : Subgroup H) :
    let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
    (Subgroup.center (CT.preimage M)).map (j.comp (CT.proj.comp (CT.preimage M).subtype)) =
      (Subgroup.center (C.preimage (M.map j))).map
        (C.proj.comp (C.preimage (M.map j)).subtype) := by
  let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
  obtain ⟨e, he⟩ := exists_nested_preimage_equiv C j hj M
  apply map_center_eq_of_projection_equiv e
  intro x
  change C.proj (e x) = j (CT.proj x)
  rw [he]
  exact (MonoidHom.apply_ofInjective_symm hj
    ((C.proj.subgroupComap j.range) (x : C.preimage j.range))).symm

set_option backward.isDefEq.respectTransparency false in
/-- An ambient compact-image equality pulls back to the corresponding
compact-image equality for the restricted cover in torus coordinates.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem compact_center_image_of_ambient_equality
    {A : Type*} [Group A]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (j : H →* G) (hj : Function.Injective j) (M : Subgroup H)
    (M' : Subgroup A) (f : A →* H)
    (h : M'.map (j.comp f) = (Subgroup.center (C.preimage (M.map j))).map
      (C.proj.comp (C.preimage (M.map j)).subtype)) :
    let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
    M'.map f = (Subgroup.center (CT.preimage M)).map
      (M.subtype.comp (CT.proj.subgroupComap M)) := by
  let CT := doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm
  have heq : (M'.map f).map j =
      ((Subgroup.center (CT.preimage M)).map
        (M.subtype.comp (CT.proj.subgroupComap M))).map j := by
    change (M'.map f).map j =
      ((Subgroup.center (CT.preimage M)).map
        (CT.proj.comp (CT.preimage M).subtype)).map j
    rw [Subgroup.map_map, Subgroup.map_map, h]
    exact (map_center_nested_preimage_eq C j hj M).symm
  have hc := congrArg (Subgroup.comap j) heq
  simpa only [Subgroup.comap_map_eq_self_of_injective hj] using hc

end Langlands.RealCoveringGroups