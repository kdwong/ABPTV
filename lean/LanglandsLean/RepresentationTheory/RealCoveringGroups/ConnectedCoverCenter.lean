import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Covering.Basic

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

open scoped commutatorElement in
/-- For a double cover of an abelian topological group, every lift of an element
in the identity component is central. -/
theorem connectedComponentOfOne_comap_le_center
    {G E : Type*} [CommGroup G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) :
    (Subgroup.connectedComponentOfOne G).comap C.proj ≤ Subgroup.center E := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro b
  let f : G → C.proj.ker := fun x ↦ commutatorPairing C x (C.proj b)
  have hf : Continuous f := by
    apply (hp.isQuotientMap C.surjective).continuous_iff.mpr
    apply Continuous.subtype_mk
    change Continuous (fun x : E ↦ (commutatorPairing C (C.proj x) (C.proj b) : E))
    simp only [commutatorPairing_apply_proj]
    change Continuous (fun x : E ↦ x * b * x⁻¹ * b⁻¹)
    fun_prop
  let : Finite C.proj.ker := proj_ker_finite C
  have hc := (isPreconnected_connectedComponent (x := (1 : G))).image f hf.continuousOn
  have he : f (C.proj a) = f 1 := hc.subsingleton
    ⟨C.proj a, ha, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩
  have hh := congrArg (fun z : C.proj.ker ↦ (z : E)) he
  simp only [f, commutatorPairing_apply_proj, commutatorPairing_one_left, Subgroup.coe_one] at hh
  exact (commutatorElement_eq_one_iff_mul_comm.mp hh).symm

/-- A double cover of an abelian topological group with finitely many connected
components has center of finite index. -/
theorem finiteIndex_center_of_abelian_coveringMap
    {G E : Type*} [CommGroup G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) : (Subgroup.center E).FiniteIndex := by
  have hG : (Subgroup.connectedComponentOfOne G).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : ((Subgroup.connectedComponentOfOne G).comap C.proj).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_comap_of_surjective _ C.surjective]
    exact hG.index_ne_zero
  exact Subgroup.finiteIndex_of_le (connectedComponentOfOne_comap_le_center C hp)

/-- The centre of a double cover of a locally connected abelian group is open. -/
theorem isOpen_center_of_abelian_coveringMap
    {G E : Type*} [CommGroup G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup E] [LocallyConnectedSpace G] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) : IsOpen (Subgroup.center E : Set E) := by
  let H := (Subgroup.connectedComponentOfOne G).comap C.proj
  have hH : IsOpen (H : Set E) := by
    change IsOpen ((C.proj : E → G) ⁻¹' connectedComponent (1 : G))
    exact isOpen_connectedComponent.preimage hp.continuous
  exact (Subgroup.center E).isOpen_of_mem_nhds
    (Filter.mem_of_superset (hH.mem_nhds H.one_mem) (connectedComponentOfOne_comap_le_center C hp))

end Langlands.RealCoveringGroups
