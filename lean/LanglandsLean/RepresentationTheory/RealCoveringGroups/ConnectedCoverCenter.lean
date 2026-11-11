import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The global center of a connected double cover

The home node is `unitary_shimura.connected_cover_center`.
-/

namespace Langlands.RealCoveringGroups

/-- The inverse image of the center under a central double cover with connected
source is the center of the covering group.

Blueprint: unitary_shimura.connected_cover_center
-/
theorem center_eq_preimage_center_of_preconnected
    {G E : Type*} [Group G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [PreconnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) :
    Subgroup.center E = C.preimage (Subgroup.center G) := by
  ext x
  constructor
  · intro hx
    change C.proj x ∈ Subgroup.center G
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    obtain ⟨y, rfl⟩ := C.surjective g
    simpa only [map_mul] using congrArg C.proj (hx y)
  · intro hx
    change C.proj x ∈ Subgroup.center G at hx
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro y
    let : Finite C.proj.ker := proj_ker_finite C
    let f : E → C.proj.ker := fun t ↦ ⟨t * x / (x * t), by
      change C.proj (t * x / (x * t)) = 1
      rw [map_div, map_mul, map_mul, hx (C.proj t), div_self']⟩
    have hf : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hy := congrArg (fun v : C.proj.ker ↦ (v : E))
      (TotallyDisconnectedSpace.eq_of_continuous f hf y 1)
    apply div_eq_one.mp
    simpa [f] using hy

end Langlands.RealCoveringGroups
