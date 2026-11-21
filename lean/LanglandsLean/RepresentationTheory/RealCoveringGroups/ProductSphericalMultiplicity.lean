import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCartanFixedTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining
import Mathlib.LinearAlgebra.Contraction

/-! # Spherical multiplicity on a product of normalizer quotients -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
