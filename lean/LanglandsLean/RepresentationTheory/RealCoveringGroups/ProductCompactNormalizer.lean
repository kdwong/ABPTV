import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentMultiplicity

/-! # Compact normalizers of direct products -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {G H : Type*} [Group G] [Group H]

private theorem normalizer_prod_subgroups (A : Subgroup G) (B : Subgroup H) :
    Subgroup.normalizer (A.prod B : Set (G × H)) =
      (Subgroup.normalizer (A : Set G)).prod (Subgroup.normalizer (B : Set H)) := by
  ext x
  simp only [Subgroup.mem_prod, Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    exact ⟨fun a ↦ by simpa using h (a, 1), fun b ↦ by simpa using h (1, b)⟩
  · rintro ⟨hG, hH⟩ ⟨a, b⟩
    exact and_congr (hG a) (hH b)

variable (A K : Subgroup G) (B L : Subgroup H)

local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "D[" A "," K "]" => Subgroup.subgroupOf A (N[A, K])

/-- The compact normalizer of a product is the product of the compact
normalizers, with the canonical coordinates on representatives.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def productCompactNormalizerEquiv :
    ↥(N[A.prod B, K.prod L]) ≃* ↥(N[A, K]) × ↥(N[B, L]) := by
  have h : N[A.prod B, K.prod L] = (N[A, K]).prod (N[B, L]) := by
    rw [normalizer_prod_subgroups]
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_prod]
    tauto
  exact (MulEquiv.subgroupCongr h).trans (Subgroup.prodEquiv _ _)

/-- The two coordinates of the normalizer comparison are the original
coordinates of its elements.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem productCompactNormalizerEquiv_val (x : ↥(N[A.prod B, K.prod L])) :
    ((productCompactNormalizerEquiv A K B L x).1.val,
      (productCompactNormalizerEquiv A K B L x).2.val) = x.val := by
  rfl

set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ D[A, K]

set_option backward.isDefEq.respectTransparency false in
/-- The Weyl quotient of a product of compact normalizers is the
product of their Weyl quotients.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def productCompactNormalizerQuotientEquiv : W[A.prod B, K.prod L] ≃* W[A, K] × W[B, L] := by
  let e := productCompactNormalizerEquiv A K B L
  let p := ((QuotientGroup.mk' (D[A, K])).prodMap (QuotientGroup.mk' (D[B, L]))).comp e.toMonoidHom
  have hp : Function.Surjective p := by
    rintro ⟨u, v⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
    refine ⟨e.symm (u, v), ?_⟩
    change ((QuotientGroup.mk' (D[A, K])).prodMap (QuotientGroup.mk' (D[B, L])))
      (e (e.symm (u, v))) = (QuotientGroup.mk u, QuotientGroup.mk v)
    rw [e.apply_symm_apply]
    rfl
  have hker : p.ker = D[A.prod B, K.prod L] := by
    ext x
    change (QuotientGroup.mk (e x).1, QuotientGroup.mk (e x).2) = (1 : W[A, K] × W[B, L]) ↔
      x.val ∈ A.prod B
    rw [← productCompactNormalizerEquiv_val A K B L x]
    simp only [Prod.mk_eq_one, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_prod]
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)

/-- The product quotient isomorphism sends a representative to the
classes of its two normalizer coordinates.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem productCompactNormalizerQuotientEquiv_mk (x : ↥(N[A.prod B, K.prod L])) :
    productCompactNormalizerQuotientEquiv A K B L (QuotientGroup.mk x) =
      (QuotientGroup.mk (productCompactNormalizerEquiv A K B L x).1,
        QuotientGroup.mk (productCompactNormalizerEquiv A K B L x).2) := by
  rfl

end Langlands.RealCoveringGroups
