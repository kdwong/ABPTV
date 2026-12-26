import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleySphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorReduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSphericalExteriorReduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSphericalExteriorReduction

/-! # Spherical multiplicities of the standard split orthogonal compact products -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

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

end

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J U V : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local notation "SO[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "𝔬[" X "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so X ℝ)
local notation "𝔬₁" => 𝔬[J]
set_option quotPrecheck false in
local notation "deletion[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation

attribute [local instance] complexModuleReal complexModuleScalarTower

section TypeB

local notation "J₀" => Unit ⊕ J
local instance : LinearOrder J₀ := inferInstanceAs (LinearOrder (Unit ⊕ₗ J))
local notation "𝔬₀" => 𝔬[J₀]
local notation "Kᵦ" => SO[J₀] × SO[J]
local notation "Iᵦ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₀) 𝓘(ℝ, ↥𝔬₁)
set_option quotPrecheck false in
local notation "eB" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ J₀)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "b₁" => (MonoidHom.fst SO[J₀] SO[J]).comp (Nᵦ).subtype
set_option quotPrecheck false in
local notation "b₂" => (MonoidHom.snd SO[J₀] SO[J]).comp (Nᵦ).subtype
local notation "trivB" => Representation.trivial ℂ (Nᵦ : Type _) ℂ
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := J)).toMonoidHom
set_option quotPrecheck false in
local notation "subsetB[" k "]" => (signedSubsetRepresentation (ι := J) k).comp qB
set_option quotPrecheck false in
local notation "rowB[" k "]" => (deletion[k]).comp (SemidirectProduct.rightHom.comp qB)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The nonzero spherical multiplicity of a smooth irreducible odd orthogonal
compact product representation is irreducible and has one of the indicated
Weyl labels if the two long reference rotations and a short rotation have
level at most two.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem typeB_sphericalMultiplicity_classEquiv_of_referenceRotationBounds
    (τ : FDRep ℂ Kᵦ) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ)
    (e a : Fin 2 ⊕ U ≃ J₀) (f : Fin 2 ⊕ V ≃ J)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := Iᵦ) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hs : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (rootCompactGenerator (I := Iᵦ) (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2)
    [Nontrivial (NormalizerMultiplicity Mᵦ (τ.ρ.comp (Nᵦ).subtype) trivB)] :
    let m := normalizerMultiplicityRepresentation Mᵦ (τ.ρ.comp (Nᵦ).subtype) trivB
    Representation.IsIrreducible m ∧
      (m = 1 ∨ (∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
        Nonempty (Representation.Equiv m rowB[k])) ∨
        ∃ k, k ≤ Fintype.card J ∧ Nonempty (Representation.Equiv m subsetB[k])) := by
  intro m
  obtain ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, hCases⟩ :=
    exists_orthogonalProductExteriorReduction_of_referenceRotationBounds τ hτ e f hl
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let π := Representation.tprod (δ.ρ.comp b₁) (η.ρ.comp b₂)
  let F' : Representation.Equiv π (τ.ρ.comp (Nᵦ).subtype) :=
    Representation.Equiv.mk F.toLinearEquiv (fun g ↦ F.isIntertwining' g.val)
  let mπ := normalizerMultiplicityRepresentation Mᵦ π trivB
  let H : Representation.Equiv m mπ := normalizerSphericalMultiplicityEquiv_precomp Mᵦ F'
  let : Nontrivial (NormalizerMultiplicity Mᵦ
      (Representation.tprod (δ.ρ.comp b₁) (η.ρ.comp b₂)) trivB) :=
    H.toLinearEquiv.symm.toEquiv.nontrivial
  rcases hCases with ⟨r, k, hr, hk, i, j, hi, hj⟩ | ⟨hδ₀, hη₂⟩ | ⟨_, _, h⟩
  · have hr' : 2 * r ≤ Fintype.card J + 1 := by
      simp only [Fintype.card_sum, Fintype.card_unit] at hr
      omega
    have hk' : 2 * k ≤ Fintype.card J := by omega
    obtain ⟨hI, hW⟩ := typeB_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings
      δ.ρ η.ρ r k hr' hk' i j hi hj
    let : Representation.IsIrreducible mπ := hI
    refine ⟨irreducible_of_representationEquiv H, Or.inr (Or.inr ?_)⟩
    rcases hW with ⟨_, ⟨G⟩⟩ | ⟨_, ⟨G⟩⟩
    · exact ⟨k, by omega, ⟨H.trans G⟩⟩
    · exact ⟨Fintype.card J - k, Nat.sub_le _ _, ⟨H.trans G⟩⟩
  · let s := Equiv.sumComm J Unit
    obtain ⟨hI, hW⟩ := orthogonalProductSphericalMultiplicity_classEquiv_of_trivial_positive
      s inferInstance η.ρ δ.ρ hδ₀ hη f hη₂ (inferInstance :
        Nontrivial (NormalizerMultiplicity Mᵦ π trivB))
    let : Representation.IsIrreducible mπ := hI
    refine ⟨irreducible_of_representationEquiv H, ?_⟩
    rcases hW with htriv | ⟨k, hk, ⟨G⟩⟩
    · exact Or.inl (representation_eq_one_of_equiv H htriv)
    · have hG : Representation.Equiv mπ rowB[k] := by
        rw [← orthogonalProductUnsignedWeylAction_typeB]
        exact G
      exact Or.inr (Or.inl ⟨k, hk, ⟨H.trans hG⟩⟩)
  · exact (h ⟨a, hs⟩).elim

end TypeB

section TypeD

local notation "Kᵈ" => SO[J] × SO[J]
local notation "Iᵈ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₁) 𝓘(ℝ, ↥𝔬₁)
local notation "eD" => Function.Embedding.refl J
local notation "Nᵈ" => orthogonalProductSplitNormalizer eD
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "M'" => (orthogonalProductSplitWeylAction eD).ker
set_option quotPrecheck false in
local notation "d₁" => (MonoidHom.fst SO[J] SO[J]).comp (Nᵈ).subtype
set_option quotPrecheck false in
local notation "d₂" => (MonoidHom.snd SO[J] SO[J]).comp (Nᵈ).subtype
local notation "trivD" => Representation.trivial ℂ (Nᵈ : Type _) ℂ
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := J)).toMonoidHom
local notation "D" => evenSignedPermutation (ι := J)
set_option quotPrecheck false in
local notation "permD" => SemidirectProduct.rightHom.comp ((D).subtype.comp qD)
set_option quotPrecheck false in
local notation "subsetD[" k "]" => (signedSubsetRepresentation (ι := J) k).comp ((D).subtype.comp qD)
set_option quotPrecheck false in
local notation "middleD[" k "," h "," a "]" =>
  (evenSignedSubsetEigenspace (ι := J) k h a).toRepresentation.comp qD
set_option quotPrecheck false in
local notation "rowD[" k "]" => (deletion[k]).comp permD
set_option quotPrecheck false in
local notation "q'" => (QuotientGroup.quotientMulEquivOfEq
  (typeD_splitWeylAction_ker_eq_splitAction (J := J)))

omit [Nonempty J] in
/-- The two signed actions in type D have the same kernel and induce
equivalent spherical multiplicities on their canonically identified quotients. -/
def typeDSphericalMultiplicityEquiv_fullSigned
    {X : Type*} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ (Nᵈ : Type _) X) :
    Representation.Equiv ((normalizerMultiplicityRepresentation M' π trivD).comp
      (q').toMonoidHom) (normalizerMultiplicityRepresentation Mᵈ π trivD) := by
  let p := MonoidHom.id (Nᵈ : Type _)
  have hp : (Mᵈ).map p = M' := by
    simpa only [p, Subgroup.map_id] using typeD_splitWeylAction_ker_eq_splitAction (J := J)
  let mapQ := QuotientGroup.map Mᵈ M' p ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hp))
  have hQ : mapQ = (q').toMonoidHom := by
    apply MonoidHom.ext
    intro w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    rfl
  have H := normalizerSphericalMultiplicityEquiv_comp_of_map_eq Mᵈ M' p hp π
  change Representation.Equiv ((normalizerMultiplicityRepresentation M' π trivD).comp mapQ)
    (normalizerMultiplicityRepresentation Mᵈ (π.comp p) trivD) at H
  rw [hQ] at H
  exact (show π.comp p = π from MonoidHom.comp_id π) ▸ H

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
/-- The nonzero spherical multiplicity of a smooth irreducible equal
orthogonal compact product representation is irreducible and has one
of the indicated Weyl labels if both reference orientations have level
at most two.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem typeD_sphericalMultiplicity_classEquiv_of_referenceRotationBounds
    (τ : FDRep ℂ Kᵈ) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ)
    (e : Fin 2 ⊕ U ≃ J) (f : Fin 2 ⊕ V ≃ J)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := Iᵈ) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2)
    [Nontrivial (NormalizerMultiplicity Mᵈ (τ.ρ.comp (Nᵈ).subtype) trivD)] :
    let m := normalizerMultiplicityRepresentation Mᵈ (τ.ρ.comp (Nᵈ).subtype) trivD
    Representation.IsIrreducible m ∧
      (m = 1 ∨ (∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
        Nonempty (Representation.Equiv m rowD[k])) ∨
        (∃ k, 2 * k < Fintype.card J ∧ Nonempty (Representation.Equiv m subsetD[k])) ∨
        ∃ (k : ℕ) (h : 2 * k = Fintype.card J) (a : ℂ),
          a * a = 1 ∧ Nonempty (Representation.Equiv m middleD[k,h,a])) := by
  intro m
  obtain ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, hCases⟩ :=
    exists_orthogonalProductExteriorReduction_of_referenceRotationBounds τ hτ e f hl
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let π := Representation.tprod (δ.ρ.comp d₁) (η.ρ.comp d₂)
  let F' : Representation.Equiv π (τ.ρ.comp (Nᵈ).subtype) :=
    Representation.Equiv.mk F.toLinearEquiv (fun g ↦ F.isIntertwining' g.val)
  let mπ := normalizerMultiplicityRepresentation Mᵈ π trivD
  let H : Representation.Equiv m mπ := normalizerSphericalMultiplicityEquiv_precomp Mᵈ F'
  let : Nontrivial (NormalizerMultiplicity Mᵈ π trivD) :=
    H.toLinearEquiv.symm.toEquiv.nontrivial
  let m' := normalizerMultiplicityRepresentation M' π trivD
  let E : Representation.Equiv (m'.comp (q').toMonoidHom) mπ :=
    typeDSphericalMultiplicityEquiv_fullSigned π
  let : Nontrivial (NormalizerMultiplicity M' π trivD) :=
    E.toLinearEquiv.toEquiv.nontrivial
  have oneFactor (hi : Representation.IsIrreducible m')
      (hc : m' = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
        Nonempty (Representation.Equiv m' ((deletion[k]).comp
          (orthogonalProductUnsignedWeylAction eD)))) :
      Representation.IsIrreducible m ∧
        (m = 1 ∨ ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
          Nonempty (Representation.Equiv m rowD[k])) := by
    let q := (q').toMonoidHom
    let L := H.trans E.symm
    let : Representation.IsIrreducible (m'.comp q) :=
      (irreducible_comp_surjective_iff q (q').surjective m').mpr hi
    refine ⟨irreducible_of_representationEquiv L, ?_⟩
    rcases hc with ht | ⟨k, hk, ⟨G⟩⟩
    · have ht' : m'.comp q = 1 := by
        rw [ht]
        rfl
      exact Or.inl (representation_eq_one_of_equiv L ht')
    · have G' : Representation.Equiv (m'.comp q) rowD[k] := by
        rw [← orthogonalProductUnsignedWeylAction_typeD, ← MonoidHom.comp_assoc]
        exact Representation.Equiv.mk G.toLinearEquiv (fun w ↦ G.isIntertwining' (q w))
      exact Or.inr ⟨k, hk, ⟨L.trans G'⟩⟩
  rcases hCases with ⟨r, k, hr, hk, i, j, hi, hj⟩ | ⟨hδ₀, hη₂⟩ | ⟨hη₀, hδ₂, _⟩
  · have hr' : 2 * r ≤ Fintype.card J := by omega
    have hk' : 2 * k ≤ Fintype.card J := by omega
    obtain ⟨_, hI, hW⟩ := typeD_sphericalMultiplicity_classEquiv_of_exteriorEmbeddings
      δ.ρ η.ρ r k hr' hk' i j hi hj
    let : Representation.IsIrreducible mπ := hI
    refine ⟨irreducible_of_representationEquiv H, Or.inr (Or.inr ?_)⟩
    rcases hW with ⟨h, ⟨G⟩⟩ | ⟨h, a, b, ha, hb, ⟨G⟩⟩
    · exact Or.inl ⟨r, by omega, ⟨H.trans G⟩⟩
    · have hab : (a * b) * (a * b) = 1 := by
        rw [mul_mul_mul_comm, ha, hb, ← mul_pow]
        norm_num
      exact Or.inr ⟨r, h, a * b, hab, ⟨H.trans G⟩⟩
  · let s := Equiv.sumEmpty J (PEmpty : Type)
    obtain ⟨hI, hW⟩ := orthogonalProductSphericalMultiplicity_classEquiv_of_trivial_positive
      s inferInstance η.ρ δ.ρ hδ₀ hη f hη₂ (inferInstance :
        Nontrivial (NormalizerMultiplicity M' π trivD))
    obtain ⟨hi, hc⟩ := oneFactor hI hW
    exact ⟨hi, hc.imp_right Or.inl⟩
  · obtain ⟨hI, hW⟩ := typeD_sphericalMultiplicity_classEquiv_of_trivial_negative
      inferInstance δ.ρ η.ρ hη₀ hδ e hδ₂ (inferInstance :
        Nontrivial (NormalizerMultiplicity M' π trivD))
    obtain ⟨hi, hc⟩ := oneFactor hI hW
    exact ⟨hi, hc.imp_right Or.inl⟩

end TypeD

end Langlands.RealCoveringGroups
