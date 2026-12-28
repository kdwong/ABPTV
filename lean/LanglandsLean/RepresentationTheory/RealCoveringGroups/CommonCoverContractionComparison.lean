import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential

/-!
# The original full subgroup inverse images from contraction curves

The original finite covering projections are proper. The same original
conjugation curve on the common group has relatively compact image
under one projection exactly when it has relatively compact image
under the other. Exponential naturality identifies the original curves.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold NNReal

namespace Langlands.RealCoveringGroups

/-- A proper original projection preserves and reflects compactness of
the closure of the range of an arbitrary original parametrized family.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isCompact_closure_range_comp_iff_of_isProperMap
    {T E G : Type*} [TopologicalSpace E] [TopologicalSpace G]
    [T2Space E] [T2Space G] (p : E → G) (hp : IsProperMap p) (γ : T → E) :
    IsCompact (closure (Set.range (fun t ↦ p (γ t)))) ↔
      IsCompact (closure (Set.range γ)) := by
  have hrange : Set.range (fun t ↦ p (γ t)) = p '' Set.range γ := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  rw [hrange]
  exact isCompact_closure_image_iff_of_isProperMap p hp (Set.range γ)

end Langlands.RealCoveringGroups
