import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotientImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity

/-! # Comparing compact Weyl quotients across the real and compact components -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The compact Weyl quotient calculated in the real identity component
identifies with the full compact quotient, by inclusion on representatives,
when the split Cartan intersection meets every component.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_compactNormalizerQuotientEquiv_from_identityComponent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A K : Subgroup G)
    (hmeet : ∀ x : G, ∃ m : ↥(A ⊓ K), (m : G) ∈ connectedComponent x)
    (hcomponent : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) ↔
      k ∈ connectedComponent (1 : K)) :
    let C := Subgroup.connectedComponentOfOne G
    let K₀ := Subgroup.connectedComponentOfOne K
    let B := A.comap C.subtype
    Subgroup.normalizer (B : Set C) = (Subgroup.normalizer (A : Set G)).comap C.subtype →
    ∀ (j : K₀ →* C), (∀ k : K₀, (j k).val = k.val.val) →
      let N := j.range ⊓ Subgroup.normalizer (B : Set C)
      let N' := K ⊓ Subgroup.normalizer (A : Set G)
      ∃ q : N ⧸ B.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
        ∀ (x : N) (y : N'), x.val.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y := by
  intro C K₀ B hn j hj N N'
  let H := j.range.map C.subtype
  let L := H ⊓ Subgroup.normalizer (A : Set G)
  have hHK : H ≤ K := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change (j k).val ∈ K
    rw [hj k]
    exact k.val.property
  have hprod (k : K) : ∃ m : ↥(A ⊓ K), ∃ h : H, (m : G) * (h : G) = (k : G) := by
    obtain ⟨m, h, he⟩ := compactCartan_mul_identityComponent_of_meets_components
      A K hmeet hcomponent k
    obtain ⟨k', hk', hh⟩ := h.property
    let k₀ : K₀ := ⟨k', hk'⟩
    have hH : (j k₀).val ∈ H := ⟨j k₀, ⟨k₀, rfl⟩, rfl⟩
    refine ⟨m, ⟨(j k₀).val, hH⟩, ?_⟩
    change (m : G) * (j k₀).val = (k : G)
    rw [hj k₀, show k₀.val.val = h.val from hh]
    exact he
  obtain ⟨u, hu⟩ := exists_normalizerQuotientEquiv_map_of_comap C.subtype A j.range hn
  let v := compactComponentNormalizerQuotientEquiv A K H hHK hprod
  refine ⟨u.trans v, fun x y hxy ↦ ?_⟩
  have hx : x.val.val ∈ Subgroup.normalizer (A : Set G) :=
    show x.val ∈ (Subgroup.normalizer (A : Set G)).comap C.subtype from hn ▸ x.property.2
  let z : L := ⟨x.val.val, ⟨x.val, x.property.1, rfl⟩, hx⟩
  rw [MulEquiv.trans_apply, hu x z rfl]
  change QuotientGroup.mk (⟨z.val, hHK z.property.1, z.property.2⟩ : N') =
    QuotientGroup.mk y
  exact congrArg QuotientGroup.mk (Subtype.ext hxy)

set_option backward.isDefEq.respectTransparency false in
/-- Transport a Weyl identification and its specified representatives
from the compact normalizer in the real identity component to the
full compact normalizer.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_compactWeylEquiv_on_full_normalizer
    {G W ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group W]
    (A K : Subgroup G)
    (hmeet : ∀ x : G, ∃ m : ↥(A ⊓ K), (m : G) ∈ connectedComponent x)
    (hcomponent : ∀ k : K, (k : G) ∈ connectedComponent (1 : G) ↔
      k ∈ connectedComponent (1 : K)) :
    let C := Subgroup.connectedComponentOfOne G
    let K₀ := Subgroup.connectedComponentOfOne K
    let B := A.comap C.subtype
    ∀ (hn : Subgroup.normalizer (B : Set C) = (Subgroup.normalizer (A : Set G)).comap C.subtype)
      (j : K₀ →* C), (∀ k : K₀, (j k).val = k.val.val) →
      let N := j.range ⊓ Subgroup.normalizer (B : Set C)
      let N' := K ⊓ Subgroup.normalizer (A : Set G)
      ∀ (u : N ⧸ B.subgroupOf N ≃* W) (r : ι → N) (k : ι → K),
        (∀ α, (r α).val.val = (k α).val) →
        ∃ (w : N' ⧸ A.subgroupOf N' ≃* W) (v : ι → N'),
          (∀ α, (v α).val = (k α).val) ∧
          ∀ α, w (QuotientGroup.mk (v α)) = u (QuotientGroup.mk (r α)) := by
  intro C K₀ B hn j hj N N' u r k hr
  obtain ⟨q, hq⟩ := exists_compactNormalizerQuotientEquiv_from_identityComponent
    A K hmeet hcomponent hn j hj
  let v (α : ι) : N' :=
    ⟨(r α).val.val, ⟨(hr α).symm ▸ (k α).property,
      show (r α).val ∈ (Subgroup.normalizer (A : Set G)).comap C.subtype
        from hn ▸ (r α).property.2⟩⟩
  refine ⟨q.symm.trans u, v, hr, fun α ↦ ?_⟩
  rw [MulEquiv.trans_apply, ← hq (r α) (v α) rfl, q.symm_apply_apply]

end Langlands.RealCoveringGroups
