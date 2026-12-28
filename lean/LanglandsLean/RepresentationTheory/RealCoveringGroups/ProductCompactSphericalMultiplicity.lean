import Mathlib.RepresentationTheory.Invariants
import Mathlib.Data.Complex.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExteriorTensorIntertwining
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityPullback

/-! # Spherical multiplicities of compact products -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Representation TensorProduct
open scoped BigOperators MonoidAlgebra TensorProduct

variable {G H U V : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [Invertible (Fintype.card G : ℂ)] [Invertible (Fintype.card H : ℂ)]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G U) (σ : Representation ℂ H V)

local notation "R" =>
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

private theorem averageMap_eq_sum (r : Representation ℂ G U) :
    r.averageMap = ⅟ (Fintype.card G : ℂ) • ∑ g, r g := by
  simp [Representation.averageMap, GroupAlgebra.average, map_sum]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The tensor product of the separate fixed spaces is the fixed
space for the product action. The equivalence is induced by the
tensor of the two inclusions.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def externalTensorFixedEquiv :
    ρ.invariants ⊗[ℂ] σ.invariants ≃ₗ[ℂ] Representation.invariants R := by
  let p : U →ₗ[ℂ] ρ.invariants :=
    ρ.averageMap.codRestrict _ ρ.averageMap_invariant
  let q : V →ₗ[ℂ] σ.invariants :=
    σ.averageMap.codRestrict _ σ.averageMap_invariant
  let J := TensorProduct.map ρ.invariants.subtype σ.invariants.subtype
  have hinv (z : ρ.invariants ⊗[ℂ] σ.invariants) : J z ∈ Representation.invariants R := by
    intro g
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v =>
      change TensorProduct.map (ρ g.1) (σ g.2) (J (u ⊗ₜ[ℂ] v)) = J (u ⊗ₜ[ℂ] v)
      rw [show J (u ⊗ₜ[ℂ] v) = u.val ⊗ₜ[ℂ] v.val from TensorProduct.map_tmul _ _ _ _,
        TensorProduct.map_tmul, u.property g.1, v.property g.2]
    | add x y hx hy => simp only [map_add, hx, hy]
  let e : ρ.invariants ⊗[ℂ] σ.invariants →ₗ[ℂ] Representation.invariants R :=
    J.codRestrict _ hinv
  let d := (TensorProduct.map p q).comp (Representation.invariants R).subtype
  have hp : p.comp ρ.invariants.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (ρ.averageMap_id u.val u.property)
  have hq : q.comp σ.invariants.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (σ.averageMap_id v.val v.property)
  have hleft : TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V) =
      ⅟ (Fintype.card G : ℂ) • ∑ g : G, R (g, 1) := by
    apply TensorProduct.ext'
    intro u v
    rw [averageMap_eq_sum]
    simp [Representation.tprod_apply, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
  have hright : TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap =
      ⅟ (Fintype.card H : ℂ) • ∑ h : H, R (1, h) := by
    apply TensorProduct.ext'
    intro u v
    rw [averageMap_eq_sum]
    simp [Representation.tprod_apply, TensorProduct.tmul_sum]
  have hf (x : Representation.invariants R) :
      TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V) x.val = x.val := by
    rw [hleft]
    have hx (g : G) : R (g, 1) x.val = x.val := x.property (g, 1)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  have hg (x : Representation.invariants R) :
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap x.val = x.val := by
    rw [hright]
    have hx (h : H) : R (1, h) x.val = x.val := x.property (1, h)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  refine { e with invFun := d, left_inv := ?_, right_inv := ?_ }
  · intro z
    change (TensorProduct.map p q) (J z) = z
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hq, TensorProduct.map_id]
    rfl
  · intro x
    apply Subtype.ext
    change J ((TensorProduct.map p q) x.val) = x.val
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    change TensorProduct.map ρ.averageMap σ.averageMap x.val = x.val
    have he : TensorProduct.map ρ.averageMap σ.averageMap =
        (TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V)).comp
          (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [he, LinearMap.comp_apply, hg x, hf x]

/-- The product fixed-space comparison acts on a pure tensor by
the tensor of the two inclusions.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem externalTensorFixedEquiv_tmul (u : ρ.invariants) (v : σ.invariants) :
    (externalTensorFixedEquiv ρ σ (u ⊗ₜ[ℂ] v)).val = u.val ⊗ₜ[ℂ] v.val := by
  change TensorProduct.map ρ.invariants.subtype σ.invariants.subtype (u ⊗ₜ[ℂ] v) = _
  exact TensorProduct.map_tmul _ _ _ _

end

section

open Representation
open scoped TensorProduct

private theorem dual_comp {G H U : Type*} [Group G] [Group H] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ H U) (p : G →* H) :
    Representation.dual (ρ.comp p) = ρ.dual.comp p := by
  apply MonoidHom.ext
  intro g
  simp only [Representation.dual_apply, MonoidHom.comp_apply, map_inv]

private def dualTensorEquiv {G U V : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G V) :
    (ρ.dual.tprod σ.dual).Equiv (ρ.tprod σ).dual := by
  refine Representation.Equiv.mk (TensorProduct.dualDistribEquiv ℂ U V) ?_
  intro g
  apply TensorProduct.ext
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro l
  change TensorProduct.dualDistrib ℂ U V ((ρ.dual.tprod σ.dual) g (f ⊗ₜ[ℂ] l)) =
    (ρ.tprod σ).dual g (TensorProduct.dualDistrib ℂ U V (f ⊗ₜ[ℂ] l))
  rw [Representation.tprod_apply, TensorProduct.map_tmul]
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change TensorProduct.dualDistrib ℂ U V (ρ.dual g f ⊗ₜ[ℂ] σ.dual g l) (u ⊗ₜ[ℂ] v) =
    TensorProduct.dualDistrib ℂ U V (f ⊗ₜ[ℂ] l) ((ρ.tprod σ) g⁻¹ (u ⊗ₜ[ℂ] v))
  rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
    TensorProduct.dualDistrib_apply]
  rfl

section Normalizers

variable {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal]
  [Fintype A] [Fintype B]
  [Invertible (Fintype.card A : ℂ)] [Invertible (Fintype.card B : ℂ)]
  (ρ : Representation ℂ G U) (σ : Representation ℂ H V)

set_option quotPrecheck false in
local notation "R" => Representation.tprod
  (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))
set_option quotPrecheck false in
local notation "R₀" => Representation.tprod ((ρ.comp A.subtype).comp (MonoidHom.fst A B))
  ((σ.comp B.subtype).comp (MonoidHom.snd A B))
local notation "q" => QuotientGroup.prodMulEquiv A B
set_option quotPrecheck false in
local notation "p₁" => (MonoidHom.fst (G ⧸ A) (H ⧸ B)).comp (q).toMonoidHom
set_option quotPrecheck false in
local notation "p₂" => (MonoidHom.snd (G ⧸ A) (H ⧸ B)).comp (q).toMonoidHom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The tensor of the separate fixed-space representations is
equivariantly identified with the fixed-space representation of the
product, along the product isomorphism of normalizer quotients.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def externalTensorQuotientFixedEquiv :
    (Representation.tprod ((ρ.quotientToInvariants A).comp p₁)
      ((σ.quotientToInvariants B).comp p₂)).Equiv
      ((R).quotientToInvariants (A.prod B)) := by
  have hI : (Representation.invariants R₀) =
      Representation.invariants ((R).comp (A.prod B).subtype) := by
    ext z
    constructor
    · intro h g
      exact h (A.prodEquiv B g)
    · intro h g
      exact h ((A.prodEquiv B).symm g)
  let e := (externalTensorFixedEquiv (ρ.comp A.subtype) (σ.comp B.subtype)).trans
    (LinearEquiv.ofEq _ _ hI)
  have he (u : Representation.invariants (ρ.comp A.subtype))
      (v : Representation.invariants (σ.comp B.subtype)) :
      (e (u ⊗ₜ[ℂ] v)).val = u.val ⊗ₜ[ℂ] v.val :=
    externalTensorFixedEquiv_tmul (ρ.comp A.subtype) (σ.comp B.subtype) u v
  refine Representation.Equiv.mk e ?_
  intro x
  obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk_surjective x
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (e ((Representation.tprod ((ρ.quotientToInvariants A).comp p₁)
        ((σ.quotientToInvariants B).comp p₂)) (QuotientGroup.mk (g, h)) (u ⊗ₜ[ℂ] v))).val =
    R (g, h) (e (u ⊗ₜ[ℂ] v)).val
  rw [Representation.tprod_apply, TensorProduct.map_tmul, he, he,
    Representation.tprod_apply, TensorProduct.map_tmul]
  rfl

variable [Module.Finite ℂ U] [Module.Finite ℂ V]
  [Fintype (A.prod B)] [Invertible (Fintype.card (A.prod B) : ℂ)]

local notation "M[" D "," τ "]" =>
  normalizerMultiplicityRepresentation D τ (Representation.trivial ℂ _ ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Spherical multiplicities on the product of two normalizers are
the external tensor products of the separate spherical multiplicities,
on the product of the two normalizer quotients.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def externalTensorSphericalMultiplicityEquiv :
    (Representation.tprod ((M[A, ρ]).comp p₁) ((M[B, σ]).comp p₂)).Equiv (M[A.prod B, R]) := by
  let a := normalizerSphericalMultiplicityEquivDualInvariants A ρ
  let b := normalizerSphericalMultiplicityEquivDualInvariants B σ
  let c := tensorIntertwiningMapComp p₁ p₂ a.toIntertwiningMap b.toIntertwiningMap
  let k := c.ofBijective (TensorProduct.congr a.toLinearEquiv b.toLinearEquiv).bijective
  let l := dualTensorEquiv ((ρ.quotientToInvariants A).comp p₁)
    ((σ.quotientToInvariants B).comp p₂)
  let m := representationContragredientEquiv (externalTensorQuotientFixedEquiv A B ρ σ)
  let n := (normalizerSphericalMultiplicityEquivDualInvariants (A.prod B) R).symm
  refine k.trans ?_
  rw [← dual_comp (ρ.quotientToInvariants A) p₁, ← dual_comp (σ.quotientToInvariants B) p₂]
  exact l.trans (m.trans n)

end Normalizers

end

section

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

end

open Representation
open scoped TensorProduct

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
