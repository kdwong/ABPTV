import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Quotients of the normalizer in a subgroup -/

namespace Langlands.RealCoveringGroups

variable {E G : Type*} [Group E] [Group G]

instance normal_subgroupOf_inf_normalizer (A K : Subgroup G) :
    (A.subgroupOf (K ⊓ Subgroup.normalizer A)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right

/-- A homomorphism carrying a subgroup and its normalizer into the
corresponding subgroups induces a homomorphism on the normalizer quotients.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def normalizerQuotientMap (f : E →* G) (B L : Subgroup E) (A K : Subgroup G)
    (hn : L ⊓ Subgroup.normalizer B ≤ (K ⊓ Subgroup.normalizer A).comap f)
    (hb : B ≤ A.comap f) :
    (↥(L ⊓ Subgroup.normalizer B) ⧸ B.subgroupOf (L ⊓ Subgroup.normalizer B)) →*
      (↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)) :=
  QuotientGroup.map _ _
    ((f.comp (L ⊓ Subgroup.normalizer B).subtype).codRestrict _ (fun x ↦ hn x.property))
    (fun _ hx ↦ hb hx)

/-- If membership in the denominator is reflected by the homomorphism,
the induced map on normalizer quotients is injective.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem normalizerQuotientMap_injective (f : E →* G) (B L : Subgroup E) (A K : Subgroup G)
    (hn : L ⊓ Subgroup.normalizer B ≤ (K ⊓ Subgroup.normalizer A).comap f)
    (hb : B ≤ A.comap f) (hback : A.comap f ≤ B) :
    Function.Injective (normalizerQuotientMap f B L A K hn hb) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro x hx
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  change QuotientGroup.mk (⟨f x, hn x.property⟩ : ↥(K ⊓ Subgroup.normalizer A)) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (hback hx))

/-- A surjective homomorphism identifies the quotient of the normalizer in
the inverse image of `K` by the inverse image of the Cartan intersection
with the original quotient.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.root_endpoint_and_weyl_comparisons
-/
noncomputable def normalizerQuotientComapEquiv (f : E →* G) (hf : Function.Surjective f)
    (A K : Subgroup G) :
    (↥(K.comap f ⊓ Subgroup.normalizer (A.comap f)) ⧸
        (A.comap f).subgroupOf (K.comap f ⊓ Subgroup.normalizer (A.comap f))) ≃*
      (↥(K ⊓ Subgroup.normalizer A) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer A)) := by
  have hn : K.comap f ⊓ Subgroup.normalizer (A.comap f) =
      (K ⊓ Subgroup.normalizer A).comap f := by
    rw [← Subgroup.comap_normalizer_eq_of_surjective A hf, Subgroup.comap_inf]
  let q := normalizerQuotientMap f (A.comap f) (K.comap f) A K hn.le le_rfl
  refine MulEquiv.ofBijective q ⟨normalizerQuotientMap_injective _ _ _ _ _ _ _ le_rfl, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, hy⟩ := hf (x : G)
  have hym : y ∈ K.comap f ⊓ Subgroup.normalizer (A.comap f) := by
    rw [hn, Subgroup.mem_comap, hy]
    exact x.property
  refine ⟨QuotientGroup.mk ⟨y, hym⟩, ?_⟩
  simp only [q, normalizerQuotientMap]
  exact congrArg QuotientGroup.mk (Subtype.ext hy)

end Langlands.RealCoveringGroups
