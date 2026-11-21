import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSignedSubsetOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization

/-! # Compact realizations of the signed Weyl classes in split orthogonal coordinates -/

noncomputable section

open Matrix Module Representation Set
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] {ι : Type*}

local notation "SO[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "𝔬[" X "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so X ℝ)

local instance orthogonalSignedRealizationRealModule (A : Type*) [AddCommGroup A] [Module ℂ A] : Module ℝ A :=
  Module.restrictScalars ℝ ℂ A

local instance orthogonalSignedRealizationScalarTower (A : Type*) [AddCommGroup A] [Module ℂ A] :
    IsScalarTower ℝ ℂ A :=
  IsScalarTower.restrictScalars ℝ ℂ A

section TypeB

local notation "J₀" => (Unit ⊕ J)
local instance orthogonalSignedRealizationPositiveOrder : LinearOrder J₀ :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))

set_option quotPrecheck false in
local notation "eB" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ J₀)
local notation "Kᵦ" => (SO[J₀] × SO[J])
local notation "𝔬₀" => 𝔬[J₀]
local notation "𝔬₁" => 𝔬[J]
local notation "Iᵦ" => (ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₀) 𝓘(ℝ, ↥𝔬₁))
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := J)).toMonoidHom
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp qB
local notation "Ext[" r "," s "]" => orthogonalProductExteriorRepresentation (P := J₀) (Q := J) r s
local notation "V[" r "," s "]" => ((⋀[ℂ]^r (J₀ → ℂ)) ⊗[ℂ] (⋀[ℂ]^s (J → ℂ)))
local notation "hExt[" r "," s "]" =>
  isSmoothFiniteRepresentation_orthogonalProductExterior (P := J₀) (Q := J) r s

omit [Nonempty J] in
private theorem typeBExteriorTensorRestriction (r s : ℕ) :
    (Ext[r,s]).comp (Nᵦ).subtype = typeBExteriorTensorRepresentation (J := J) r s := by
  apply MonoidHom.ext
  intro g
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- At a generator family of level two on the bounded exterior tensors,
each signed subset class occurs in the spherical multiplicity of a smooth
irreducible compact representation of level at most two in type B.

Blueprint: unitary_shimura.orthogonal_signed_subset_occurrence
-/
theorem exists_typeBCompactSignedRealization (Z : ι → GroupLieAlgebra Iᵦ Kᵦ)
    (hlevel : ∀ r s, 2 * r ≤ Fintype.card J + 1 → 2 * s ≤ Fintype.card J →
      HasRepresentationLevelAtMost (V := V[r,s]) (K := Kᵦ) (I := Iᵦ)
        inferInstance Ext[r,s] hExt[r,s] Z 2)
    (l : ℕ) (hl : l ≤ Fintype.card J) :
    ∃ (τ : FDRep ℂ Kᵦ)
      (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) (inferInstance : Module.Finite ℂ τ) τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap T[l] (normalizerMultiplicityRepresentation Mᵦ
        (τ.ρ.comp (Nᵦ).subtype) (Representation.trivial ℂ Nᵦ ℂ)), Function.Injective j := by
  obtain ⟨k, b, hr, hs, j, hj⟩ := exists_typeBExteriorTensorSphericalEmbedding (J := J) l hl
  let r := k + b.toNat
  let : AddCommGroup V[r,k] := Module.addCommMonoidToAddCommGroup ℂ
  have ht : Representation.IsIrreducible T[l] :=
    (irreducible_comp_surjective_iff qB (typeB_splitWeylEquiv (J := J)).surjective
      (signedSubsetRepresentation (ι := J) l)).mpr (signedSubsetRepresentation_irreducible l hl)
  have hJ : ∃ j₀ : IntertwiningMap T[l] (normalizerMultiplicityRepresentation (F := V[r,k]) Mᵦ
      ((Ext[r,k]).comp (Nᵦ).subtype) (Representation.trivial ℂ Nᵦ ℂ)), Function.Injective j₀ := by
    rw [typeBExteriorTensorRestriction]
    exact ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hJ
  exact exists_smooth_bounded_summand_of_normalizerSphericalEmbedding (I' := Iᵦ) (X := V[r,k])
    Nᵦ Mᵦ Ext[r,k] inferInstance hExt[r,k] Z 2 (hlevel r k hr hs) T[l] ht j₀ hj₀

set_option backward.isDefEq.respectTransparency false in
/-- The signed subset realization for a family of standard orthogonal generators. -/
theorem exists_typeBCompactSignedRealization_of_standardGenerators
    {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (Z : ι → GroupLieAlgebra Iᵦ Kᵦ) (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (l : ℕ) (hl : l ≤ Fintype.card J) :
    ∃ (τ : FDRep ℂ Kᵦ)
      (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) (inferInstance : Module.Finite ℂ τ) τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap T[l] (normalizerMultiplicityRepresentation Mᵦ
        (τ.ρ.comp (Nᵦ).subtype) (Representation.trivial ℂ Nᵦ ℂ)), Function.Injective j :=
  exists_typeBCompactSignedRealization Z
    (fun r s _ _ ↦ hasRepresentationLevelAtMost_orthogonalProductExterior
      (P := J₀) (Q := J) r s Z hZ) l hl

end TypeB

section TypeD

local notation "Kᵈ" => (SO[J] × SO[J])
local notation "𝔬₁" => 𝔬[J]
local notation "Iᵈ" => (ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₁) 𝓘(ℝ, ↥𝔬₁))
local notation "Nᵈ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := J)).toMonoidHom
local notation "D" => evenSignedPermutation (ι := J)
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp ((D).subtype.comp qD)
local notation "Ext[" k "]" => orthogonalProductExteriorRepresentation (P := J) (Q := J) k k
local notation "V[" k "]" => ((⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (J → ℂ)))
local notation "hExt[" k "]" => isSmoothFiniteRepresentation_orthogonalProductExterior (P := J) (Q := J) k k

omit [Nonempty J] in
private theorem typeDExteriorTensorRestriction (k : ℕ) :
    (Ext[k]).comp (Nᵈ).subtype = typeDExteriorTensorRepresentation (J := J) k := by
  apply MonoidHom.ext
  intro g
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A generator family of level two on the exterior tensor realizes each
irreducible even signed subset constituent in a smooth irreducible compact type
of level at most two in type D.

Blueprint: unitary_shimura.orthogonal_signed_subset_occurrence
-/
theorem exists_typeDCompactSignedRealization (k : ℕ) (Z : ι → GroupLieAlgebra Iᵈ Kᵈ)
    (hlevel : HasRepresentationLevelAtMost (V := V[k]) (K := Kᵈ) (I := Iᵈ)
      inferInstance Ext[k] hExt[k] Z 2)
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (t : Representation ℂ (Nᵈ ⧸ Mᵈ) X) (ht : Representation.IsIrreducible t)
    (i : IntertwiningMap t T[k]) (hi : Function.Injective i) :
    ∃ (τ : FDRep ℂ Kᵈ)
      (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) (inferInstance : Module.Finite ℂ τ) τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap t (normalizerMultiplicityRepresentation Mᵈ
        (τ.ρ.comp (Nᵈ).subtype) (Representation.trivial ℂ Nᵈ ℂ)), Function.Injective j := by
  obtain ⟨j, hj⟩ := exists_typeDExteriorTensorSphericalEmbedding (J := J) k
  let : AddCommGroup V[k] := Module.addCommMonoidToAddCommGroup ℂ
  have hJ : ∃ j₀ : IntertwiningMap T[k] (normalizerMultiplicityRepresentation (F := V[k]) Mᵈ
      ((Ext[k]).comp (Nᵈ).subtype) (Representation.trivial ℂ Nᵈ ℂ)), Function.Injective j₀ := by
    rw [typeDExteriorTensorRestriction]
    exact ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hJ
  exact exists_smooth_bounded_summand_of_normalizerSphericalEmbedding (I' := Iᵈ) (X := V[k])
    Nᵈ Mᵈ Ext[k] inferInstance hExt[k] Z 2 hlevel t ht (j₀.comp i) (hj₀.comp hi)

end TypeD

end Langlands.RealCoveringGroups
