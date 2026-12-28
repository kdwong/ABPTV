import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Basic

/-! # Subgroups meeting every connected component -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The identity component is a normal subgroup, since conjugation is
continuous and fixes the identity. -/
theorem connectedComponentOfOne_normal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro x hx g
  have hg : Continuous (fun y : G ↦ g * y * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h := hg.mapsTo_connectedComponent (1 : G) hx
  change g * x * g⁻¹ ∈ connectedComponent (1 : G)
  simpa only [mul_one, mul_inv_cancel] using h

set_option backward.isDefEq.respectTransparency false in
/-- A subgroup meeting every connected component surjects onto the
quotient by the identity component. -/
theorem surjective_componentQuotient_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Subgroup G) (hM : ∀ x : G, ∃ m : M, (m : G) ∈ connectedComponent x) :
    let G₀ := Subgroup.connectedComponentOfOne G
    let : G₀.Normal := connectedComponentOfOne_normal G
    Function.Surjective ((QuotientGroup.mk' G₀).comp M.subtype) := by
  dsimp only
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨m, hm⟩ := hM x
  refine ⟨m, ?_⟩
  symm
  apply QuotientGroup.eq.mpr
  have hc : Continuous (fun z : G ↦ x⁻¹ * z) := continuous_const.mul continuous_id
  have h := hc.mapsTo_connectedComponent x hm
  change x⁻¹ * (m : G) ∈ connectedComponent (1 : G)
  simpa only [inv_mul_cancel] using h

/-- If a subgroup of the inducing subgroup meets every connected component,
every group element is a product of an inducing-subgroup element and an
element of the identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_mul_identityComponent_of_meets_components
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B M : Subgroup G) (hMB : M ≤ B)
    (hM : ∀ x : G, ∃ m : M, (m : G) ∈ connectedComponent x) :
    ∀ g : G, ∃ b : B, ∃ s : Subgroup.connectedComponentOfOne G, (b : G) * (s : G) = g := by
  let G₀ := Subgroup.connectedComponentOfOne G
  let : G₀.Normal := connectedComponentOfOne_normal G
  let q := QuotientGroup.mk' G₀
  have hq := surjective_componentQuotient_of_meets_components M hM
  intro g
  obtain ⟨m, hm⟩ := hq (q g)
  have hm' : q (m : G) = q g := hm
  have hs : (m : G)⁻¹ * g ∈ G₀ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((m : G)⁻¹ * g) = 1
    rw [map_mul, map_inv, hm', inv_mul_cancel]
  exact ⟨⟨m, hMB m.property⟩, ⟨(m : G)⁻¹ * g, hs⟩, mul_inv_cancel_left (m : G) g⟩

end Langlands.RealCoveringGroups
