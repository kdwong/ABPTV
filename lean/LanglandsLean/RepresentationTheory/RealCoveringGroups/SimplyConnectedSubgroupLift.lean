import Mathlib.Topology.Homotopy.Lifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-!
# The identity component over a simply connected subgroup

The home node is `unitary_shimura.simply_connected_subgroup_lift`.
The unique identity-preserving section has image the original identity
component of the covering group.
-/

namespace Langlands.RealCoveringGroups

open Topology

/-- Over a simply connected, locally path-connected group the covering
projection has a unique continuous homomorphic section, whose image is
the identity component of the covering group.

Blueprint: unitary_shimura.simply_connected_subgroup_lift
-/
theorem existsUnique_covering_section_of_simplyConnected
    {H E : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SimplyConnectedSpace H] [LocallyPathConnectedSpace H]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* H) (hp : IsCoveringMap (p : E → H)) :
    ∃! s : H →* E, Continuous s ∧ p.comp s = MonoidHom.id H ∧
      Set.range s = connectedComponent (1 : E) := by
  obtain ⟨f, ⟨hf1, hfproj⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id H) (1 : H) (1 : E) (map_one p)
  have hproj (x : H) : p (f x) = x := congrFun hfproj x
  have hmul (x y : H) : f (x * y) = f x * f y := by
    have he := hp.eq_of_comp_eq
      (g₁ := fun v : H × H ↦ f (v.1 * v.2))
      (g₂ := fun v : H × H ↦ f v.1 * f v.2)
      (f.continuous.comp continuous_mul)
      ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
      (by funext v; simp only [Function.comp_apply, hproj, map_mul])
      (1, 1) (by simp [hf1])
    exact congrFun he (x, y)
  let s : H →* E := ⟨⟨f, hf1⟩, hmul⟩
  have hEq : Set.EqOn (f ∘ p) id (connectedComponent (1 : E)) :=
    hp.eqOn_of_comp_eqOn isPreconnected_connectedComponent
      (f.continuous.comp hp.continuous).continuousOn continuous_id.continuousOn
      (fun x _ ↦ hproj (p x)) mem_connectedComponent (by simp [hf1])
  have hRange : Set.range s = connectedComponent (1 : E) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      change f x ∈ connectedComponent (1 : E)
      have hx : x ∈ connectedComponent (1 : H) := by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        trivial
      simpa only [hf1] using f.continuous.mapsTo_connectedComponent 1 hx
    · intro x hx
      exact ⟨p x, hEq hx⟩
  refine ⟨s, ⟨f.continuous, MonoidHom.ext hproj, hRange⟩, ?_⟩
  intro g hg
  apply MonoidHom.ext
  exact congrFun (hp.eq_of_comp_eq hg.1 f.continuous
    (by funext x; exact (DFunLike.congr_fun hg.2.1 x).trans (hproj x).symm)
    (1 : H) (by simp))

end Langlands.RealCoveringGroups
