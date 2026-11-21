import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotientImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient

/-! # Spherical compact multiplicity in an image subgroup -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- When the normalizer of the inverse image is the inverse image of
the normalizer, the induced equivalence of normalizer quotients
identifies the whole spherical multiplicity of a representation of
the compact image with that of its pullback.

Blueprint: unitary_shimura.compact_component_multiplicity
-/
theorem exists_sphericalCompactMultiplicityEquiv_of_image
    {E G : Type*} [Group E] [Group G] (f : E →* G) (A : Subgroup G) (L : Subgroup E)
    (hn : Subgroup.normalizer (A.comap f : Set E) = (Subgroup.normalizer (A : Set G)).comap f) :
    let B := A.comap f
    let H := L.map f
    let N := L ⊓ Subgroup.normalizer (B : Set E)
    let N' := H ⊓ Subgroup.normalizer (A : Set G)
    ∃ q : N ⧸ B.subgroupOf N ≃* N' ⧸ A.subgroupOf N',
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ (X : Type*) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ H X),
        Nonempty (Representation.Equiv
          ((compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A H)).comp
            q.toMonoidHom)
          (compactMultiplicityRepresentation (μ := ρ.comp (f.subgroupMap L))
            (trivial_comp_cartan_inclusion B L))) := by
  intro B H N N'
  obtain ⟨q, hq⟩ := exists_normalizerQuotientEquiv_map_of_comap f A L hn
  have hn' (x : N) : f x.val ∈ N' := by
    refine ⟨⟨x.val, x.property.1, rfl⟩, ?_⟩
    exact show x.val ∈ (Subgroup.normalizer (A : Set G)).comap f from hn ▸ x.property.2
  let p : N →* N' := (f.comp N.subtype).codRestrict N' hn'
  let M := B ⊓ L
  let M' := A ⊓ H
  let m : M →* M' := (f.comp M.subtype).codRestrict M' (fun x ↦
    ⟨x.property.1, x.val, x.property.2, rfl⟩)
  have hm : Function.Surjective m := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property.2
    have hxB : x ∈ B := by
      change f x ∈ A
      rw [hxy]
      exact y.property.1
    exact ⟨⟨x, hxB, hx⟩, Subtype.ext hxy⟩
  refine ⟨q, hq, fun X _ _ ρ ↦ ?_⟩
  exact ⟨(sphericalCompactMultiplicityEquiv_of_surjectiveCartan B L A H
    (f.subgroupMap L) m hm (fun _ ↦ rfl) p q.toMonoidHom (fun _ ↦ rfl)
    (fun x ↦ hq x (p x) rfl) ρ).symm⟩

end Langlands.RealCoveringGroups
