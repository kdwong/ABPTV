import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotients

/-! # Normalizer quotients in an image subgroup -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- When the inverse image of the normalizer equals the normalizer of
the inverse image, the quotient for a subgroup identifies with that for
its image, by the given homomorphism on representatives.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_normalizerQuotientEquiv_map_of_comap
    {E G : Type*} [Group E] [Group G] (f : E →* G) (A : Subgroup G) (L : Subgroup E)
    (h : Subgroup.normalizer (A.comap f : Set E) = (Subgroup.normalizer (A : Set G)).comap f) :
    let B := A.comap f
    let K := L.map f
    let N := L ⊓ Subgroup.normalizer (B : Set E)
    let N' := K ⊓ Subgroup.normalizer (A : Set G)
    ∃ q : N ⧸ B.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
      ∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y := by
  intro B K N N'
  have hn : N ≤ N'.comap f := by
    intro x hx
    have hy : x ∈ (Subgroup.normalizer (A : Set G)).comap f := h ▸ hx.2
    exact ⟨⟨x, hx.1, rfl⟩, hy⟩
  let F := normalizerQuotientMap f B L A K hn le_rfl
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, hx, hxy⟩ := y.property.1
    have hn' : x ∈ Subgroup.normalizer (B : Set E) := by
      rw [h, Subgroup.mem_comap, hxy]
      exact y.property.2
    refine ⟨QuotientGroup.mk (⟨x, hx, hn'⟩ : N), ?_⟩
    change QuotientGroup.mk (⟨f x, hn ⟨hx, hn'⟩⟩ : N') = QuotientGroup.mk y
    exact congrArg QuotientGroup.mk (Subtype.ext hxy)
  refine ⟨MulEquiv.ofBijective F ⟨normalizerQuotientMap_injective _ _ _ _ _ _ _ le_rfl, hF⟩, ?_⟩
  intro x y hy
  change QuotientGroup.mk (⟨f x.val, hn x.property⟩ : N') = QuotientGroup.mk y
  exact congrArg QuotientGroup.mk (Subtype.ext hy)

end Langlands.RealCoveringGroups
