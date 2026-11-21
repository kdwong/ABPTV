import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleySphericalMultiplicity

/-! # Individual spherical irreducibility when one orthogonal factor is trivial -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J T U β X : Type*} [Fintype J] [DecidableEq J] [LinearOrder J] [Nonempty J]
  [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
  [Fintype β] [DecidableEq β]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "SO[" V "]" => (Matrix.specialOrthogonalGroup V ℝ : Type _)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "I₂" => 𝓘(ℝ, ↥S₂)
set_option quotPrecheck false in
local notation "shared[" s "]" =>
  (⟨fun j ↦ s (.inl j), fun _ _ h ↦ Sum.inl.inj (Equiv.injective s h)⟩ : J ↪ T)
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "Nₐ" => (K ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ)))
set_option quotPrecheck false in
local notation "Mₐ" => (A).subgroupOf Nₐ
set_option quotPrecheck false in
local notation "Wₐ" => ↥Nₐ ⧸ Mₐ
set_option quotPrecheck false in
local notation "permutation" => (typeACompactWeylEquiv (ι := J)).toMonoidHom
set_option quotPrecheck false in
local notation "deleteType[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation

set_option backward.isDefEq.respectTransparency false in
omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] [Fintype β] [DecidableEq β]
  [LinearOrder J] [Module ℝ X] [IsScalarTower ℝ ℂ X] in
private theorem orthogonalWeylClass_of_typeAPullback
    {W Y : Type*} [Group W] [AddCommGroup Y] [Module ℂ Y]
    {r : Representation ℂ Wₐ X} {m : Representation ℂ W Y}
    (q : W →* Wₐ) (hq : Function.Surjective q)
    (p : W →* Equiv.Perm J) (hp : (permutation).comp q = p)
    (E : Representation.Equiv (r.comp q) m)
    (hI : Representation.IsIrreducible r)
    (hclass : r = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
      Nonempty (Representation.Equiv r (deleteType[k].comp permutation))) :
    Representation.IsIrreducible m ∧ (m = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
      Nonempty (Representation.Equiv m (deleteType[k].comp p))) := by
  let : Representation.IsIrreducible (r.comp q) :=
    (irreducible_comp_surjective_iff q hq r).mpr hI
  refine ⟨irreducible_of_representationEquiv E.symm, ?_⟩
  rcases hclass with htriv | ⟨k, hk, ⟨F⟩⟩
  · have h : r.comp q = 1 := by
      rw [htriv]
      rfl
    exact Or.inl (representation_eq_one_of_equiv E.symm h)
  · have F' : Representation.Equiv (r.comp q) (deleteType[k].comp p) := by
      rw [← hp, ← MonoidHom.comp_assoc]
      exact Representation.Equiv.mk F.toLinearEquiv (fun w ↦ F.isIntertwining' (q w))
    exact Or.inr ⟨k, hk, ⟨E.symm.trans F'⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- With trivial positive action and level at most two on a negative
coordinate plane, the nonzero full spherical multiplicity is irreducible
and is trivial or an inflated two-row deletion representation.

Blueprint: unitary_shimura.orthogonal_one_factor_spherical_multiplicity
-/
theorem orthogonalProductSphericalMultiplicity_classEquiv_of_trivial_positive
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (s : J ⊕ U ≃ T) (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO[J] X) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ SO[T] Y) [Representation.IsIrreducible σ] (hσ : σ = 1)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (f : Fin 2 ⊕ β ≃ J)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := I₂) (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let N := orthogonalProductSplitNormalizer (shared[s])
    let M := (orthogonalProductSplitWeylAction (shared[s])).ker
    let r := Representation.tprod (σ.comp ((MonoidHom.fst SO[T] SO[J]).comp N.subtype))
      (ρ.comp ((MonoidHom.snd SO[T] SO[J]).comp N.subtype))
    let m := normalizerMultiplicityRepresentation M r (Representation.trivial ℂ N ℂ)
    Nontrivial (NormalizerMultiplicity M r (Representation.trivial ℂ N ℂ)) →
    Representation.IsIrreducible m ∧ (m = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
      Nonempty (Representation.Equiv m (deleteType[k].comp
        (orthogonalProductUnsignedWeylAction (shared[s]))))) := by
  intro N M r m hn
  let := hn
  let rₐ := ρ.comp (typeACompactNormalizerToOrthogonal (ι := J))
  let R := normalizerMultiplicityRepresentation Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)
  let q := orthogonalProductTypeAQuotientProjection s
  obtain ⟨F⟩ := exists_orthogonalProductSphericalMultiplicityEquiv_typeA_of_trivial_positive s σ hσ ρ
  let E : Representation.Equiv (R.comp q) m := F
  let : Nontrivial (NormalizerMultiplicity Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)) :=
    E.toLinearEquiv.toEquiv.nontrivial
  obtain ⟨hR, hclass⟩ :=
    typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound f hX ρ hs hl
  exact orthogonalWeylClass_of_typeAPullback (r := R) q
    (orthogonalProductTypeANormalizerProjection_quotient_surjective s) _
    (orthogonalProductTypeAQuotientProjection_permutation s) E hR hclass

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] in
/-- In equal dimension with trivial negative action and level at most two
on a positive coordinate plane, the nonzero spherical multiplicity is
irreducible and is trivial or an inflated two-row deletion representation.

Blueprint: unitary_shimura.orthogonal_one_factor_spherical_multiplicity
-/
theorem typeD_sphericalMultiplicity_classEquiv_of_trivial_negative
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO[J] X) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ SO[J] Y) [Representation.IsIrreducible σ] (hσ : σ = 1)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (a : Fin 2 ⊕ β ≃ J)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := I₂) (typeACompactPlaneRotation a)
        (typeACompactPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let e := Function.Embedding.refl J
    let N := orthogonalProductSplitNormalizer e
    let M := (orthogonalProductSplitWeylAction e).ker
    let r := Representation.tprod (ρ.comp ((MonoidHom.fst SO[J] SO[J]).comp N.subtype))
      (σ.comp ((MonoidHom.snd SO[J] SO[J]).comp N.subtype))
    let m := normalizerMultiplicityRepresentation M r (Representation.trivial ℂ N ℂ)
    Nontrivial (NormalizerMultiplicity M r (Representation.trivial ℂ N ℂ)) →
    Representation.IsIrreducible m ∧ (m = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
      Nonempty (Representation.Equiv m (deleteType[k].comp
        (orthogonalProductUnsignedWeylAction e)))) := by
  intro e N M r m hn
  let := hn
  let rₐ := ρ.comp (typeACompactNormalizerToOrthogonal (ι := J))
  let R := normalizerMultiplicityRepresentation Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)
  let s := Equiv.sumEmpty J (PEmpty : Type)
  let q := orthogonalProductTypeAQuotientProjection s
  obtain ⟨F⟩ := exists_typeD_sphericalMultiplicityEquiv_typeA_of_trivial_negative.{_, _, _, 0} ρ σ hσ
  let E : Representation.Equiv (R.comp q) m := F
  let : Nontrivial (NormalizerMultiplicity Mₐ rₐ (Representation.trivial ℂ ↥Nₐ ℂ)) :=
    E.toLinearEquiv.toEquiv.nontrivial
  obtain ⟨hR, hclass⟩ := typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound a hX ρ hs hl
  exact orthogonalWeylClass_of_typeAPullback (r := R) q
    (orthogonalProductTypeANormalizerProjection_quotient_surjective s) _
    (orthogonalProductTypeAQuotientProjection_permutation s) E hR hclass

end Langlands.RealCoveringGroups
