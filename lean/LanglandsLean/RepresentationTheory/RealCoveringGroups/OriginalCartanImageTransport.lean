import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverBaseEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover

/-!
# Returning a Cartan image to the original covering group

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
An injective inclusion identifies the torus with its actual image subgroup.
Transport the restricted double cover back through the standard image
equivalence, and then push a proved centre-image equality forward. The total
group of the restricted cover remains the original inverse-image subgroup.
-/

namespace Langlands.RealCoveringGroups

variable {A H G E : Type*} [Group A] [Group H] [Group G] [Group E]

/-- A centre-image equality for the cover expressed in torus coordinates
pushes forward to the actual original inverse-image Cartan subgroup.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem range_comp_eq_original_center_image
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (j : H →* G) (hj : Function.Injective j) (f : A →* H)
    (h : f.range = (Subgroup.center (C.preimage j.range)).map
      (doubleCoverOfBaseEquiv (preimageCover C j.range) (MonoidHom.ofInjective hj).symm).proj) :
    (j.comp f).range = (Subgroup.center (C.preimage j.range)).map
      (C.proj.comp (C.preimage j.range).subtype) := by
  rw [MonoidHom.range_comp, h, Subgroup.map_map]
  congr 1
  ext z
  change j ((MonoidHom.ofInjective hj).symm ((C.proj.subgroupComap j.range) z)) = C.proj z
  exact MonoidHom.apply_ofInjective_symm hj ((C.proj.subgroupComap j.range) z)

end Langlands.RealCoveringGroups