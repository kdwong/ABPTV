import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness of the original finite covering

The saturation of an original closed subset is the finite union of its
original kernel translates. Quotient-map closedness and finite original
fibres prove properness of the original projection. Properness then
preserves and reflects compactness of original subset closures.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- An original surjective covering homomorphism with finite original
kernel is a proper map, with no restriction on the covering degree.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteKernelCovering_isProperMap
    {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G))
    (hsurj : Function.Surjective p) [Finite p.ker] : IsProperMap (p : E → G) := by
  classical
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp.continuous, ?_, ?_⟩
  · intro S hS
    have hsaturation : p ⁻¹' (p '' S) = ⋃ z : p.ker, (fun y : E ↦ (z : E) * y) '' S := by
      ext x
      constructor
      · rintro ⟨y, hy, hpy⟩
        let z : p.ker := ⟨x * y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hpy, mul_inv_cancel]⟩
        exact Set.mem_iUnion.mpr ⟨z, y, hy, by simp only [z, mul_assoc, inv_mul_cancel,
          mul_one]⟩
      · intro hx
        obtain ⟨z, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        exact ⟨y, hy, by rw [map_mul, z.property, one_mul]⟩
    apply ((hp.isQuotientMap hsurj).isClosed_preimage).mp
    rw [hsaturation]
    exact isClosed_iUnion_of_finite (fun z : p.ker ↦ (Homeomorph.mulLeft (z : E)).isClosedMap S hS)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    apply Set.Finite.isCompact
    apply (Set.finite_range (fun z : p.ker ↦ (z : E) * x)).subset
    intro u hu
    have hpu : p u = p x := (Set.mem_singleton_iff.mp hu).trans hx.symm
    let z : p.ker := ⟨u * x⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hpu, mul_inv_cancel]⟩
    exact ⟨z, by simp only [z, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- Compactness of the closure of an original subset is preserved and
reflected by a proper map between Hausdorff spaces.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isCompact_closure_image_iff_of_isProperMap
    {E G : Type*} [TopologicalSpace E] [TopologicalSpace G] [T2Space E] [T2Space G]
    (p : E → G) (hp : IsProperMap p) (S : Set E) :
    IsCompact (closure (p '' S)) ↔ IsCompact (closure S) := by
  constructor
  · intro himage
    have hcompact := hp.isCompact_preimage himage
    have hsub : S ⊆ p ⁻¹' closure (p '' S) := fun x hx ↦ subset_closure ⟨x, hx, rfl⟩
    exact hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closure.preimage hp.continuous))
  · intro hS
    have hcompact : IsCompact (p '' closure S) := hS.image hp.continuous
    have hsub : p '' S ⊆ p '' closure S := Set.image_mono subset_closure
    exact hcompact.of_isClosed_subset isClosed_closure (closure_minimal hsub hcompact.isClosed)

end Langlands.RealCoveringGroups
