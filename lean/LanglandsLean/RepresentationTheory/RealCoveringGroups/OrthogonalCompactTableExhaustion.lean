import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactExteriorExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDCompactExteriorExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactPetiteFamilies
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorReduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalOneFactorSphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSphericalExteriorReduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSphericalExteriorReduction

/-! # Spherical multiplicities of the standard split orthogonal compact products -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J U V : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local notation "SO[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "𝔬[" X "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so X ℝ)
local notation "𝔬₁" => 𝔬[J]
set_option quotPrecheck false in
local notation "deletion[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation

local instance orthogonalTableExhaustionRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X

local instance orthogonalTableExhaustionScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

section TypeB

local notation "J₀" => Unit ⊕ₗ J
local instance orthogonalTableExhaustionPositiveOrder : LinearOrder J₀ :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))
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

set_option maxHeartbeats 2600000 in
/-- The displayed compact types and the trivial type exhaust the spherical petite family.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeB_compactTable_exhaustion_of_referenceRotationBounds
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
    [hSpherical : Nontrivial (NormalizerMultiplicity Mᵦ (τ.ρ.comp (Nᵦ).subtype) trivB)] :
    IsTypeBCompactTableType τ.ρ := by
  obtain ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, hCases⟩ :=
    exists_orthogonalProductExteriorReduction_of_referenceRotationBounds τ hτ e f hl
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let π := Representation.tprod (δ.ρ.comp b₁) (η.ρ.comp b₂)
  let F' : Representation.Equiv π (τ.ρ.comp (Nᵦ).subtype) :=
    Representation.Equiv.mk F.toLinearEquiv (fun g ↦ F.isIntertwining' g.val)
  let mπ := normalizerMultiplicityRepresentation Mᵦ π trivB
  let H := normalizerSphericalMultiplicityEquiv_precomp Mᵦ F'
  let : Nontrivial (NormalizerMultiplicity Mᵦ
      (Representation.tprod (δ.ρ.comp b₁) (η.ρ.comp b₂)) trivB) :=
    H.toLinearEquiv.symm.toEquiv.nontrivial
  rcases hCases with ⟨r, k, hr, hk, i, j, hi, hj⟩ | ⟨hδ₀, hη₂⟩ | ⟨_, _, h⟩
  · have hr' : 2 * r ≤ Fintype.card J + 1 := by
      change r ≤ Fintype.card (Unit ⊕ J) / 2 at hr
      simp only [Fintype.card_sum, Fintype.card_unit] at hr
      omega
    obtain ⟨b, hb, hC⟩ := typeB_compactEquiv_table_of_exteriorEmbeddings
      δ.ρ η.ρ r k hr' (by omega) i j hi hj
    rcases hC with ⟨hn, ⟨E⟩⟩ | ⟨h, a, ha, ⟨E⟩⟩
    · exact Or.inr (Or.inl ⟨k, b, by omega, by omega, hn, ⟨F.symm.trans E⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, b, h, a, ha, ⟨F.symm.trans E⟩⟩))
  · obtain ⟨G⟩ := exists_tensorEquiv_comp_of_trivial_left (k := ℂ)
      (MonoidHom.fst SO[J₀] SO[J]) (MonoidHom.snd SO[J₀] SO[J]) δ.ρ η.ρ hδ₀
    have hC := typeACompact_exhaustion_of_trivial_positive (T := J₀) (Equiv.sumComm J Unit)
      inferInstance η.ρ δ.ρ hδ₀ hη f hη₂
      (inferInstance : Nontrivial (NormalizerMultiplicity Mᵦ π trivB))
    rcases hC with htrivial | hfamily
    · obtain ⟨E⟩ := htrivial
      exact Or.inl ⟨(F.symm.trans G).trans
        (compactEquiv_comp E (MonoidHom.snd SO[J₀] SO[J]))⟩
    · obtain ⟨k, hk, p, c, hc, ⟨E⟩⟩ := hfamily
      exact Or.inr (Or.inr (Or.inr ⟨k, hk, p, c, hc,
        ⟨(F.symm.trans G).trans (compactEquiv_comp E (MonoidHom.snd SO[J₀] SO[J]))⟩⟩))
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

set_option maxHeartbeats 2700000 in
/-- The displayed compact types and the trivial type exhaust the spherical petite family.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeD_compactTable_exhaustion_of_referenceRotationBounds
    (τ : FDRep ℂ Kᵈ) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ)
    (e : Fin 2 ⊕ U ≃ J) (f : Fin 2 ⊕ V ≃ J)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := Iᵈ) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2)
    [Nontrivial (NormalizerMultiplicity Mᵈ (τ.ρ.comp (Nᵈ).subtype) trivD)] :
    IsTypeDCompactTableType τ.ρ := by
  obtain ⟨δ, η, hδ, hη, hδi, hηi, ⟨F⟩, hCases⟩ :=
    exists_orthogonalProductExteriorReduction_of_referenceRotationBounds τ hτ e f hl
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let π := Representation.tprod (δ.ρ.comp d₁) (η.ρ.comp d₂)
  let F' : Representation.Equiv π (τ.ρ.comp (Nᵈ).subtype) :=
    Representation.Equiv.mk F.toLinearEquiv (fun g ↦ F.isIntertwining' g.val)
  let mπ := normalizerMultiplicityRepresentation Mᵈ π trivD
  let H := normalizerSphericalMultiplicityEquiv_precomp Mᵈ F'
  let : Nontrivial (NormalizerMultiplicity Mᵈ π trivD) :=
    H.toLinearEquiv.symm.toEquiv.nontrivial
  let m' := normalizerMultiplicityRepresentation M' π trivD
  let E : Representation.Equiv (m'.comp (q').toMonoidHom) mπ :=
    typeDSphericalMultiplicityEquiv_fullSigned π
  let : Nontrivial (NormalizerMultiplicity M' π trivD) :=
    E.toLinearEquiv.toEquiv.nontrivial
  rcases hCases with ⟨r, s, hr, hs, i, j, hi, hj⟩ | ⟨hδ₀, hη₂⟩ | ⟨hη₀, hδ₂, _⟩
  · obtain ⟨hrs, hC⟩ := typeD_compactEquiv_table_of_exteriorEmbeddings
      δ.ρ η.ρ r s (by omega) (by omega) i j hi hj
    rcases hC with ⟨hr, ⟨G⟩⟩ | ⟨h, a, b, ha, hb, ⟨G⟩⟩
    · exact Or.inr (Or.inl ⟨r, hr, ⟨F.symm.trans G⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, h, a, b, ha, hb, ⟨F.symm.trans G⟩⟩))
  · obtain ⟨G⟩ := exists_tensorEquiv_comp_of_trivial_left (k := ℂ)
      (MonoidHom.fst SO[J] SO[J]) (MonoidHom.snd SO[J] SO[J]) δ.ρ η.ρ hδ₀
    have hC := typeACompact_exhaustion_of_trivial_positive
      (Equiv.sumEmpty J (PEmpty : Type)) inferInstance η.ρ δ.ρ hδ₀ hη f hη₂
      (inferInstance : Nontrivial (NormalizerMultiplicity M' π trivD))
    rcases hC with htrivial | hfamily
    · obtain ⟨G₀⟩ := htrivial
      exact Or.inl ⟨(F.symm.trans G).trans
        (compactEquiv_comp G₀ (MonoidHom.snd SO[J] SO[J]))⟩
    · obtain ⟨k, hk, p, c, hc, ⟨G₀⟩⟩ := hfamily
      exact Or.inr (Or.inr (Or.inr ⟨k, hk, p, c, hc,
        Or.inr ⟨(F.symm.trans G).trans
          (compactEquiv_comp G₀ (MonoidHom.snd SO[J] SO[J]))⟩⟩))
  · obtain ⟨G⟩ := exists_tensorEquiv_comp_of_trivial_left (k := ℂ)
      (MonoidHom.snd SO[J] SO[J]) (MonoidHom.fst SO[J] SO[J]) η.ρ δ.ρ hη₀
    let G' := (Representation.TensorProduct.comm
      (δ.ρ.comp (MonoidHom.fst SO[J] SO[J]))
      (η.ρ.comp (MonoidHom.snd SO[J] SO[J]))).trans G
    have hC := typeACompact_exhaustion_of_trivial_negative inferInstance δ.ρ η.ρ hη₀
      hδ e hδ₂
      (inferInstance : Nontrivial (NormalizerMultiplicity M' π trivD))
    rcases hC with htrivial | hfamily
    · obtain ⟨G₀⟩ := htrivial
      exact Or.inl ⟨(F.symm.trans G').trans
        (compactEquiv_comp G₀ (MonoidHom.fst SO[J] SO[J]))⟩
    · obtain ⟨k, hk, p, c, hc, ⟨G₀⟩⟩ := hfamily
      exact Or.inr (Or.inr (Or.inr ⟨k, hk, p, c, hc,
        Or.inl ⟨(F.symm.trans G').trans
          (compactEquiv_comp G₀ (MonoidHom.fst SO[J] SO[J]))⟩⟩))

end TypeD

end Langlands.RealCoveringGroups
