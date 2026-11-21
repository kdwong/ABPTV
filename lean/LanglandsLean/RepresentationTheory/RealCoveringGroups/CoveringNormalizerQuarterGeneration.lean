import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerWeylReflectionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerCorrespondence

/-! # Generation in the covering normalizer -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

/-- The lifts of a family of normalizer representatives generate the covering
normalizer if their images generate the linear quotient and their squares
generate the inverse image of the compact Cartan intersection.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_coveringNormalizer_quarter_generators
    {E G W J : Type*} [Group E] [Group G] [Group W]
    (p : E →* G) (hp : Function.Surjective p) (A K : Subgroup G)
    (r : J → ↥(K ⊓ Subgroup.normalizer A))
    (w : (↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)) ≃* W)
    (g : J → E) (hg : ∀ j, p (g j) = (r j : G))
    (m : J → ↥(K.comap p ⊓ A.comap p))
    (hm : ∀ j, (m j : E) = g j ^ 2)
    (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hwgen : Subgroup.closure (Set.range fun i ↦ w (QuotientGroup.mk (r i))) = ⊤) :
    let N := K.comap p ⊓ Subgroup.normalizer (A.comap p)
    let D := (A.comap p).subgroupOf N
    ∃ (q : J → N) (v : (↥N ⧸ D) ≃* W),
      (∀ i, (q i : E) = g i) ∧
      (∀ i, v (QuotientGroup.mk (q i)) = w (QuotientGroup.mk (r i))) ∧
      Subgroup.closure (Set.range q) = ⊤ := by
  intro N D
  have hN : N = (K ⊓ Subgroup.normalizer A).comap p := by
    change K.comap p ⊓ Subgroup.normalizer (A.comap p) =
      (K ⊓ Subgroup.normalizer A).comap p
    rw [← Subgroup.comap_normalizer_eq_of_surjective A hp, Subgroup.comap_inf]
  let q (j : J) : N := ⟨g j, by
    rw [hN, Subgroup.mem_comap, hg]
    exact (r j).property⟩
  let u : (↥N ⧸ D) ≃* (↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)) :=
    normalizerQuotientComapEquiv p hp A K
  let v := u.trans w
  have hq (i : J) : v (QuotientGroup.mk (q i)) = w (QuotientGroup.mk (r i)) := by
    apply congrArg w
    change QuotientGroup.mk (⟨p (g i), _⟩ : ↥(K ⊓ Subgroup.normalizer A)) =
      QuotientGroup.mk (r i)
    exact congrArg QuotientGroup.mk (Subtype.ext (hg i))
  refine ⟨q, v, fun _ ↦ rfl, hq, ?_⟩
  apply closure_eq_top_of_generating_quotient D q
  · let M := K.comap p ⊓ A.comap p
    let e : D ≃* M := normalizerCartanIntersectionEquiv (A.comap p) (K.comap p)
    let j := compactCartanNormalizerInclusion (A.comap p) (K.comap p)
    intro n hn
    let x := e (⟨n, hn⟩ : D)
    have hx : x ∈ Subgroup.closure (Set.range m) := by
      rw [hgen]
      exact Subgroup.mem_top x
    change j x ∈ _
    have hle : Subgroup.closure (Set.range m) ≤ (Subgroup.closure (Set.range q)).comap j := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change j (m i) ∈ Subgroup.closure (Set.range q)
      have h : j (m i) = q i ^ 2 := Subtype.ext (hm i)
      rw [h]
      exact (Subgroup.closure (Set.range q)).pow_mem (Subgroup.subset_closure ⟨i, rfl⟩) 2
    exact hle hx
  · apply Subgroup.map_injective (f := v.toMonoidHom) v.injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ v.surjective]
    change Subgroup.closure (Set.range fun i ↦ v (QuotientGroup.mk (q i))) = ⊤
    simpa only [hq] using hwgen

end Langlands.RealCoveringGroups

