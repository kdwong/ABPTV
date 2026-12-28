import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLieGroupImage
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.OpenSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents

/-! # The compact identity component as a subgroup of the original group -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The image of the compact identity component in the ambient group
has the Lie group structure transported from the open subgroup of the
compact group, with smooth canonical inclusion and comparison maps.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_compactIdentityImage_atlas
    {G E X : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X} (K : Subgroup G)
    [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K] [LocallyConnectedSpace K] :
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
    let K₀ := Subgroup.connectedComponentOfOne K
    let H := K₀.map K.subtype
    let S := H.subgroupOf K
    ∃ (hHK : H ≤ K) (hopen : IsOpen (S : Set K)),
      let : Fact (IsOpen (S : Set K)) := ⟨hopen⟩
      S = K₀ ∧ S.Normal ∧ CompactSpace H ∧
      ∃ c : ChartedSpace X H, let := c
        LieGroup I ∞ H ∧ ContMDiff I I ∞ (Subgroup.inclusion hHK) ∧
        ContMDiff I I ∞ (Subgroup.subgroupOfEquivOfLe hHK : S → H) ∧
        ContMDiff I I ∞ ((Subgroup.subgroupOfEquivOfLe hHK).symm : H → S) := by
  intro _ K₀ H S
  have hHK : H ≤ K := by
    rintro _ ⟨k, _, rfl⟩
    exact k.property
  have hS : S = K₀ := by
    ext k
    change k.val ∈ K₀.map K.subtype ↔ k ∈ K₀
    constructor
    · rintro ⟨u, hu, he⟩
      exact (Subtype.ext he : u = k) ▸ hu
    · intro hk
      exact ⟨k, hk, rfl⟩
  have hopen : IsOpen (S : Set K) := by
    rw [hS]
    exact isOpen_connectedComponent
  have hn : S.Normal := hS.symm ▸ connectedComponentOfOne_normal K
  let : Fact (IsOpen (S : Set K)) := ⟨hopen⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp (by
    rw [hS]
    exact isClosed_connectedComponent.isCompact)
  let e : S ≃* H := Subgroup.subgroupOfEquivOfLe hHK
  have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hcH : CompactSpace H := e.surjective.compactSpace he
  obtain ⟨c, hl, hs, hsi⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := I) e he
  let := c
  let O : TopologicalSpace.Opens K := ⟨S, hopen⟩
  have hsK : ContMDiff I I ∞ (S.subtype : S → K) := contMDiff_subtype_val (U := O)
  exact ⟨hHK, hopen, hS, hn, hcH, c, hl, hsK.comp hsi, hs, hsi⟩

end Langlands.RealCoveringGroups
