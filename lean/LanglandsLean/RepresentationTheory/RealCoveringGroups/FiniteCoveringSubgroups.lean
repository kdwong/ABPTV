import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.GroupTheory.Index

/-!
# Compact and finite subgroups under finite coverings

The actual inverse-image subgroups are compact or finite under a covering
homomorphism with finite kernel. The properness argument uses the finite
union of kernel translates and does not require a two-element kernel.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

/-- A surjective covering homomorphism with finite kernel is proper.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isProperMap_of_covering_finite_ker
    {G E : Type*} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hsurj : Function.Surjective p)
    (hp : IsCoveringMap (p : E → G)) [Finite p.ker] : IsProperMap (p : E → G) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp.continuous, ?_, ?_⟩
  · intro s hs
    have heq : p ⁻¹' (p '' s) = ⋃ z : p.ker, (fun y : E ↦ (z : E) * y) '' s := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        let z : p.ker := ⟨x * y⁻¹, by
          change p (x * y⁻¹) = 1
          simp only [map_mul, map_inv, ← hxy, mul_inv_cancel]⟩
        exact Set.mem_iUnion.mpr ⟨z, y, hy, by simp [z, mul_assoc]⟩
      · intro hx
        obtain ⟨z, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        refine ⟨y, hy, ?_⟩
        rw [map_mul, show p (z : E) = 1 from z.property, one_mul]
    apply ((hp.isQuotientMap hsurj).isClosed_preimage).mp
    rw [heq]
    exact isClosed_iUnion_of_finite (fun z ↦ (Homeomorph.mulLeft (z : E)).isClosedMap _ hs)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    apply Set.Finite.isCompact
    refine (Set.finite_range (fun z : p.ker ↦ (z : E) * x)).subset ?_
    intro u hu
    have hux : p u = p x := (Set.mem_singleton_iff.mp hu).trans hx.symm
    let z : p.ker := ⟨u * x⁻¹, by
      change p (u * x⁻¹) = 1
      simp only [map_mul, map_inv, hux, mul_inv_cancel]⟩
    exact ⟨z, by simp [z, mul_assoc]⟩

/-- The actual inverse image of a compact subgroup under a finite covering
homomorphism is compact.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem compactSpace_comap_of_covering_finite_ker
    {G E : Type*} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (hsurj : Function.Surjective p)
    (hp : IsCoveringMap (p : E → G)) [Finite p.ker]
    (K : Subgroup G) [CompactSpace K] : CompactSpace (K.comap p) :=
  isCompact_iff_compactSpace.mp
    ((isProperMap_of_covering_finite_ker p hsurj hp).isCompact_preimage
      (isCompact_iff_compactSpace.mpr ‹CompactSpace K›))

/-- The actual inverse image of a finite subgroup under a homomorphism
with finite kernel is finite.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_comap_of_finite_ker
    {G E : Type*} [Group G] [Group E] (p : E →* G) [Finite p.ker]
    (M : Subgroup G) [Finite M] : Finite (M.comap p) := by
  let f := p.subgroupComap M
  have hk : Finite f.ker :=
    Finite.of_injective (fun x : f.ker ↦ (⟨(x.val : E), by
      exact congrArg (fun z : M ↦ (z : G)) x.property⟩ : p.ker))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : p.ker ↦ (z : E)) h)))
  exact f.finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩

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
