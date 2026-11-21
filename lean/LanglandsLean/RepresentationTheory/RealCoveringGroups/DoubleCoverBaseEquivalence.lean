import RealCoveringGroup.Groups.DoubleCover
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Changing coordinates on the base of a double cover

Home entry: `unitary_shimura.central_cover_pairing`.
A base group isomorphism changes only the projection of a central double
cover, leaving its total group and its distinguished kernel element intact.
This is used for the actual torus-to-Cartan inclusion equivalence.
-/

namespace Langlands.RealCoveringGroups

variable {G H E : Type*} [Group G] [Group H] [Group E]

/-- The standard transport of a double cover along an isomorphism of its
base. Its projection is the given isomorphism after the original projection. -/
def doubleCoverOfBaseEquiv (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (e : G ≃* H) : RealCoveringGroup.AlgebraicDoubleCover H E where
  proj := e.toMonoidHom.comp C.proj
  z := C.z
  z_ne_one := C.z_ne_one
  z_mul_z := C.z_mul_z
  z_central := C.z_central
  surjective := e.surjective.comp C.surjective
  kernel_iff := by
    intro x
    change e (C.proj x) = 1 ↔ x = 1 ∨ x = C.z
    rw [← e.map_one, e.injective.eq_iff, C.kernel_iff]

/-- Transport of the base carries the original projected centre to the
projected centre of the transported cover. -/
theorem map_center_doubleCoverOfBaseEquiv (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (e : G ≃* H) :
    (Subgroup.center E).map (doubleCoverOfBaseEquiv C e).proj =
      ((Subgroup.center E).map C.proj).map e.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

@[simp] theorem doubleCoverOfBaseEquiv_proj (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (e : G ≃* H) (x : E) : (doubleCoverOfBaseEquiv C e).proj x = e (C.proj x) := rfl

@[simp] theorem doubleCoverOfBaseEquiv_z (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (e : G ≃* H) : (doubleCoverOfBaseEquiv C e).z = C.z := rfl

end Langlands.RealCoveringGroups
