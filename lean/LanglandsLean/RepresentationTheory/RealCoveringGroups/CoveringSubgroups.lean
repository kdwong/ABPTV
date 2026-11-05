import RealCoveringGroup.Groups.DoubleCover
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Central double covers over subgroups

For Ma's `RealCoveringGroup.AlgebraicDoubleCover G E`, the inverse image of a
subgroup is the existing `C.preimage H`. The restricted projection is Mathlib's
`C.proj.subgroupComap H`. It is surjective, has the original two-element kernel,
and is a covering map whenever the original projection is a covering map.

## Knowledge base

The home node is `unitary_shimura.covering_subgroups`, in the topic
`RepresentationTheory.RealCoveringGroups`. Subgroups have their existing
subspace topologies. No closedness, Lie-group, or manifold assumptions are
needed. The algebraic assertions require only groups, and the covering assertion
requires only supplied topologies and the original covering-map hypothesis.
-/

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [Group E]
variable (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H : Subgroup G)

/-- The projection from the inverse image of a subgroup onto that subgroup is
surjective.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem preimage_proj_surjective : Function.Surjective (C.proj.subgroupComap H) :=
  C.proj.subgroupComap_surjective_of_surjective H C.surjective

/-- The kernel of the restricted projection consists precisely of the elements
represented by the identity and Ma's distinguished kernel element.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem preimage_proj_kernel_iff (x : C.preimage H) :
    C.proj.subgroupComap H x = 1 ↔ (x : E) = 1 ∨ (x : E) = C.z := by
  change (⟨C.proj x, x.property⟩ : H) = 1 ↔ _
  rw [Subtype.ext_iff]
  exact C.kernel_iff x

/-- Restricting a covering projection to the inverse image of a subgroup gives
a covering map for the subspace topologies.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem preimage_proj_isCoveringMap [TopologicalSpace G] [TopologicalSpace E]
    (hp : IsCoveringMap (C.proj : E → G)) :
    IsCoveringMap (C.proj.subgroupComap H : C.preimage H → H) :=
  hp.restrictPreimage (H : Set G)

/-- The distinguished two-element kernel is finite, without a finiteness
assumption on either ambient group.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem proj_ker_finite : Finite C.proj.ker := by
  have hker : (C.proj.ker : Set E).Finite :=
    ((Set.finite_singleton C.z).insert 1).subset (by
      intro x hx
      exact (C.kernel_iff x).mp hx)
  exact hker.to_subtype

/-- The projection from the inverse image of a subgroup into the original
base group has finite kernel. This is the composite with the existing
subgroup inclusion, rather than a replacement covering map.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem preimage_proj_comp_ker_finite :
    Finite (C.proj.comp (C.preimage H).subtype).ker := by
  have : Finite C.proj.ker := proj_ker_finite C
  let f : (C.proj.comp (C.preimage H).subtype).ker → C.proj.ker :=
    fun x ↦ ⟨(x.val : E), x.property⟩
  exact Finite.of_injective f (fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : C.proj.ker ↦ (z : E)) h)))

section Compact

open Topology

private theorem proj_eq_iff_eq_or_eq_mul (x y : E) :
    C.proj x = C.proj y ↔ x = y ∨ x = C.z * y := by
  constructor
  · intro h
    have hxy : C.proj (x / y) = 1 := by rw [map_div, h, div_self']
    rcases (C.kernel_iff _).mp hxy with h' | h'
    · exact Or.inl (by simpa only [div_mul_cancel, one_mul] using congrArg (· * y) h')
    · exact Or.inr (by simpa only [div_mul_cancel] using congrArg (· * y) h')
  · rintro (rfl | rfl) <;> simp [C.proj_z]

variable [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E]

/-- The original projection of a topological central double cover is proper.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem proj_isProperMap (hp : IsCoveringMap (C.proj : E → G)) :
    IsProperMap (C.proj : E → G) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp.continuous, ?_, ?_⟩
  · intro s hs
    have heq : C.proj ⁻¹' (C.proj '' s) = s ∪ (fun y ↦ C.z * y) '' s := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        rcases (proj_eq_iff_eq_or_eq_mul C x y).mp hxy.symm with h | h
        · exact Or.inl (by simpa only [h] using hy)
        · exact Or.inr ⟨y, hy, h.symm⟩
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨y, hy, ((proj_eq_iff_eq_or_eq_mul C _ _).mpr (Or.inr rfl)).symm⟩
    apply ((hp.isQuotientMap C.surjective).isClosed_preimage).mp
    rw [heq]
    exact hs.union ((Homeomorph.mulLeft C.z).isClosedMap _ hs)
  · intro y
    obtain ⟨x, hx⟩ := C.surjective y
    apply Set.Finite.isCompact
    refine ((Set.finite_singleton (C.z * x)).insert x).subset ?_
    intro u hu
    have hux : C.proj u = C.proj x := (Set.mem_singleton_iff.mp hu).trans hx.symm
    exact (proj_eq_iff_eq_or_eq_mul C u x).mp hux

/-- The original inverse image of a compact subgroup under a central double cover is compact.

Blueprint: unitary_shimura.covering_subgroups
-/
theorem preimage_compactSpace (hp : IsCoveringMap (C.proj : E → G)) [CompactSpace H] :
    CompactSpace (C.preimage H) :=
  isCompact_iff_compactSpace.mp ((proj_isProperMap C hp).isCompact_preimage
    (isCompact_iff_compactSpace.mpr ‹CompactSpace H›))

end Compact

end Langlands.RealCoveringGroups
