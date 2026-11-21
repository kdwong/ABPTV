import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Topology.Homeomorph.Lemmas

/-! # The Levi retraction kernel in the inverse-image Borel -/

namespace Langlands.RealCoveringGroups

/-- Restricting a projection to the inverse image of a Levi subgroup
preserves its kernel with the inherited topology.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def leviBorelProjectionKernelHomeomorph {P L : Type*} [Group P] [Group L]
    [TopologicalSpace P] (p : P →* L) (D : Subgroup L) :
    (p.subgroupComap D).ker ≃ₜ p.ker where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, by
    change p x.val ∈ D
    rw [show p x.val = 1 from x.property]
    exact D.one_mem⟩, Subtype.ext x.property⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Langlands.RealCoveringGroups
