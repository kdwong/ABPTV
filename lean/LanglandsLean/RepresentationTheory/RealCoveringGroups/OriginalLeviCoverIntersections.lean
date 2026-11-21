import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-! # Subgroup inverse images in the original Levi cover -/

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [Group E]

/-- Restriction to the Levi and inverse image in the original double cover
commute on the specified subgroups.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem preimageCover_preimage_subgroupOf
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H L : Subgroup G) :
    (preimageCover C L).preimage (H.subgroupOf L) =
      (C.preimage H).subgroupOf (C.preimage L) := rfl

/-- For a subgroup contained in the Levi, its inverse image in the Levi
cover is naturally isomorphic to its original full covering inverse image.
This isomorphism identifies the distinguished kernel elements.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_preimageCover_subgroupOf_mulEquiv
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H L : Subgroup G) (hHL : H ≤ L) :
    let Q := preimageCover C L
    let P := H.subgroupOf L
    ∃ e : Q.preimage P ≃* C.preimage H,
      (∀ x, (e x : E) = ((x : C.preimage L) : E)) ∧
      e (preimageCover Q P).z = (preimageCover C H).z := by
  intro Q P
  let e := Subgroup.subgroupOfEquivOfLe
    (show C.preimage H ≤ C.preimage L from fun _ hx ↦ hHL hx)
  exact ⟨e, fun _ ↦ rfl, Subtype.ext rfl⟩

end Langlands.RealCoveringGroups
