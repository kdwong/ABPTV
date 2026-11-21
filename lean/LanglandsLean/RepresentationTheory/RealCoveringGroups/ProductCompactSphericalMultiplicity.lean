import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityPullback

/-! # Spherical multiplicities of compact products -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A K : Subgroup G) (B L : Subgroup H)
  (ρ : Representation ℂ K U) (σ : Representation ℂ L V)

local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "D[" A "," K "]" => Subgroup.subgroupOf A (N[A, K])
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ D[A, K]
local notation "π" => productCompactNormalizerQuotientEquiv A K B L
set_option quotPrecheck false in
local notation "p₁" => (MonoidHom.fst (W[A, K]) (W[B, L])).comp (π).toMonoidHom
set_option quotPrecheck false in
local notation "p₂" => (MonoidHom.snd (W[A, K]) (W[B, L])).comp (π).toMonoidHom
local notation "M[" A "," K "," τ "]" =>
  compactMultiplicityRepresentation (μ := τ) (trivial_comp_cartan_inclusion A K)
set_option quotPrecheck false in
local notation "R" => (Representation.tprod (ρ.comp (MonoidHom.fst K L))
  (σ.comp (MonoidHom.snd K L))).comp (K.prodEquiv L).toMonoidHom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The spherical multiplicity on the compact product is the external
tensor product of the two spherical multiplicities, pulled back along
the product isomorphism of the actual compact normalizer quotients.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def externalTensorCompactSphericalMultiplicityEquiv
    [Finite ↥(D[A, K])] [Finite ↥(D[B, L])] :
    (Representation.tprod ((M[A, K, ρ]).comp p₁) ((M[B, L, σ]).comp p₂)).Equiv
      (M[A.prod B, K.prod L, R]) := by
  let D₁ := D[A, K]
  let D₂ := D[B, L]
  let D := D[A.prod B, K.prod L]
  let e := productCompactNormalizerEquiv A K B L
  let p := e.toMonoidHom
  have hmem (x : ↥(N[A.prod B, K.prod L])) : x ∈ D ↔ p x ∈ D₁.prod D₂ := by
    rfl
  have hp : D.map p = D₁.prod D₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (hmem x).mpr hy, rfl⟩
  let q := QuotientGroup.map D (D₁.prod D₂) p
    ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hp))
  let q' := QuotientGroup.prodMulEquiv D₁ D₂
  have hq (x : W[A.prod B, K.prod L]) : q' (q x) = π x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [productCompactNormalizerQuotientEquiv_mk]
    rfl
  let ρN := compactNormalizerTypeRestriction A K ρ
  let σN := compactNormalizerTypeRestriction B L σ
  let RN := Representation.tprod ((ρN).comp (MonoidHom.fst ↥(N[A, K]) ↥(N[B, L])))
    ((σN).comp (MonoidHom.snd ↥(N[A, K]) ↥(N[B, L])))
  have hR : RN.comp p = compactNormalizerTypeRestriction (A.prod B) (K.prod L) R := by
    apply MonoidHom.ext
    intro x
    rfl
  let : Fintype ↥D₁ := Fintype.ofFinite _
  let : Fintype ↥D₂ := Fintype.ofFinite _
  let : Fintype ↥(D₁.prod D₂) := Fintype.ofEquiv (D₁ × D₂) (D₁.prodEquiv D₂).symm
  let : Invertible (Fintype.card ↥D₁ : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let : Invertible (Fintype.card ↥D₂ : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let : Invertible (Fintype.card ↥(D₁.prod D₂) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let c₁ := compactMultiplicityRepresentationEquivNormalizer (μ := ρ) (trivial_comp_cartan_inclusion A K)
  let c₂ := compactMultiplicityRepresentationEquivNormalizer (μ := σ) (trivial_comp_cartan_inclusion B L)
  let c := tensorIntertwiningMapComp p₁ p₂ c₁.symm.toIntertwiningMap c₂.symm.toIntertwiningMap
  let d := c.ofBijective (TensorProduct.congr c₁.symm.toLinearEquiv c₂.symm.toLinearEquiv).bijective
  let f := externalTensorSphericalMultiplicityEquiv D₁ D₂ ρN σN
  let g := normalizerSphericalMultiplicityEquiv_comp_of_map_eq D (D₁.prod D₂) p hp RN
  let j := compactMultiplicityRepresentationEquivNormalizer (μ := R)
    (trivial_comp_cartan_inclusion (A.prod B) (K.prod L))
  refine d.trans ((Representation.Equiv.mk f.toLinearEquiv ?_).trans (g.trans ?_))
  · intro x
    let m₁ := normalizerMultiplicityRepresentation D₁ ρN (Representation.trivial ℂ _ ℂ)
    let m₂ := normalizerMultiplicityRepresentation D₂ σN (Representation.trivial ℂ _ ℂ)
    have hx := f.isIntertwining' (q x)
    change f.toLinearEquiv.toLinearMap.comp
      (TensorProduct.map (m₁ (q' (q x)).1) (m₂ (q' (q x)).2)) = _ at hx
    rw [hq x] at hx
    change f.toLinearEquiv.toLinearMap.comp
      (TensorProduct.map (m₁ (π x).1) (m₂ (π x).2)) = _
    exact hx
  · rw [hR]
    exact j

end Langlands.RealCoveringGroups
