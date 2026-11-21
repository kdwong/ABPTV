import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-! # Normalizers of Cartans that centralize their identity components -/

namespace Langlands.RealCoveringGroups

/-- If a subgroup is the centralizer of its identity component, then
restriction of its normalizer commutes with restriction to a subgroup
containing that component.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem normalizer_comap_subtype_eq_of_component_centralizer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A H : Subgroup G)
    (hH : connectedComponentIn (A : Set G) 1 ⊆ (H : Set G))
    (hA : Subgroup.centralizer (connectedComponentIn (A : Set G) 1) = A) :
    Subgroup.normalizer (A.comap H.subtype : Set H) =
      (Subgroup.normalizer (A : Set G)).comap H.subtype := by
  let S := connectedComponentIn (A : Set G) 1
  let D := (A : Set G) ∩ (H : Set G)
  let N := Subgroup.normalizer (A.comap H.subtype : Set H)
  have hD : S = connectedComponentIn D 1 := by
    apply Set.Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn A.one_mem)
        (fun _ hx ↦ ⟨connectedComponentIn_subset _ _ hx, hH hx⟩)
    · exact connectedComponentIn_mono _ Set.inter_subset_left
  have hpres (g : H) (hg : g ∈ N) :
      Set.MapsTo (fun z : G ↦ (g : G) * z * (g : G)⁻¹) S S := by
    let f := fun z : G ↦ (g : G) * z * (g : G)⁻¹
    have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
    have hD' : Set.MapsTo f D D := by
      intro z hz
      have hzn : (⟨z, hz.2⟩ : H) ∈ A.comap H.subtype := hz.1
      have h := ((Subgroup.mem_normalizer_iff.mp hg) _).mp hzn
      exact ⟨h, H.mul_mem (H.mul_mem g.property hz.2) (H.inv_mem g.property)⟩
    have h₁ : (1 : G) ∈ D := ⟨A.one_mem, H.one_mem⟩
    have h₂ : f 1 = 1 := by simp [f]
    intro z hz
    have hz' := hf.continuousOn.mapsTo_connectedComponentIn h₁ (hD ▸ hz)
    rw [h₂] at hz'
    rw [hD]
    exact connectedComponentIn_mono _ hD'.image_subset hz'
  have hconj (g : H) (hg : g ∈ N) (y : G) (hy : y ∈ A) :
      (g : G) * y * (g : G)⁻¹ ∈ A := by
    rw [← hA, Subgroup.mem_centralizer_iff] at hy ⊢
    intro z hz
    have hc := hpres (g⁻¹) (N.inv_mem hg) hz
    change (g : G)⁻¹ * z * ((g : G)⁻¹)⁻¹ ∈ S at hc
    rw [inv_inv] at hc
    calc
      z * ((g : G) * y * (g : G)⁻¹) =
          (g : G) * (((g : G)⁻¹ * z * (g : G)) * y) * (g : G)⁻¹ := by group
      _ = (g : G) * (y * ((g : G)⁻¹ * z * (g : G))) * (g : G)⁻¹ := by rw [hy _ hc]
      _ = ((g : G) * y * (g : G)⁻¹) * z := by group
  ext g
  change g ∈ N ↔ (g : G) ∈ Subgroup.normalizer (A : Set G)
  constructor
  · intro hg
    rw [Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨hconj g hg y, fun hy ↦ ?_⟩
    have h := hconj (g⁻¹) (N.inv_mem hg) _ hy
    change (g : G)⁻¹ * ((g : G) * y * (g : G)⁻¹) * ((g : G)⁻¹)⁻¹ ∈ A at h
    simpa [mul_assoc] using h
  · intro hg
    rw [Subgroup.mem_normalizer_iff]
    intro y
    exact (Subgroup.mem_normalizer_iff.mp hg) (y : G)

end Langlands.RealCoveringGroups
