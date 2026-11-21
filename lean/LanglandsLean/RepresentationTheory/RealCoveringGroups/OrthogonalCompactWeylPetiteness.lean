import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification

/-! # Weyl petiteness of the standard split orthogonal compact products -/

noncomputable section

open Matrix Module Representation RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent representations have the same Weyl petiteness after pullback. -/
theorem petiteWeyl_of_equiv_pullback {H X Y : Type*} [Group H]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {r : Representation ℂ H X} {s : Representation ℂ H Y} (e : Representation.Equiv r s)
    (f : P.weylGroup →* H) (hs : IsPetiteWeylRepresentation P b (s.comp f)) :
    IsPetiteWeylRepresentation P b (r.comp f) := by
  let F := e.toIntertwiningMap
  have hF : Function.Injective F := e.injective
  have transfer (i j : ι) (h : ContainsRootPairSign P (r.comp f) i j) :
      ContainsRootPairSign P (s.comp f) i j := by
    obtain ⟨v, hv, hi, hj⟩ :=
      (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp h
    have imageEigen (k : ι) (hk : r (f (weylGroup.ofIdx P k)) v = -v) :
        s (f (weylGroup.ofIdx P k)) (F v) = -(F v) := by
      rw [← F.isIntertwining r s, hk, map_neg]
    exact (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mpr
      ⟨F v, fun h₀ ↦ hv (hF (h₀.trans (map_zero F).symm)),
        imageEigen i hi, imageEigen j hj⟩
  exact ⟨fun i hi j hj ha h ↦ hs.1 i hi j hj ha (transfer i j h),
    fun S i j hi hj ha h ↦ hs.2 S i j hi hj ha (transfer i j h)⟩

private theorem petiteWeyl_trivial_pullback {H X : Type*} [Group H]
    [AddCommGroup X] [Module ℂ X] (f : P.weylGroup →* H) :
    IsPetiteWeylRepresentation P b ((1 : Representation ℂ H X).comp f) := by
  have exclude (i j : ι) : ¬ ContainsRootPairSign P ((1 : Representation ℂ H X).comp f) i j := by
    intro h
    obtain ⟨v, hv, hi, _⟩ :=
      (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp h
    have he : v = -v := hi
    have hz : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (fun x ↦ x + v) he).trans (neg_add_cancel v)
    exact hv ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  exact ⟨fun i _ j _ _ ↦ exclude i j, fun _ i j _ _ _ ↦ exclude i j⟩

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "𝔬[" J "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local instance orthogonalWeylPetiteRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance orthogonalWeylPetiteScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

section TypeB

variable {n : ℕ}
local notation "Jᵦ" => Fin (n + 1)
local notation "J₀" => Unit ⊕ Jᵦ
local notation "𝔬₀" => 𝔬[J₀]
local notation "𝔬₁" => 𝔬[Jᵦ]
local notation "Kᵦ" => SO[J₀] × SO[Jᵦ]
local notation "Iᵦ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₀) 𝓘(ℝ, ↥𝔬₁)
set_option quotPrecheck false in
local notation "eB" => (⟨Sum.inr, Sum.inr_injective⟩ : Jᵦ ↪ J₀)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ))
local notation "trivB" => Representation.trivial ℂ (Nᵦ : Type _) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- With the reference rotation bounds in the standard type B product,
the nonzero full spherical multiplicity is irreducible and petite for
the based identification of the compact and root Weyl groups.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeB_compactSpherical_irreducible_and_weylPetite
    (s : b.support ≃ Jᵦ)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j))
    (τ : FDRep ℂ Kᵦ) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ)
    (e a : Fin 2 ⊕ U ≃ J₀) (f : Fin 2 ⊕ V ≃ Jᵦ)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := Iᵦ) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hs : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (rootCompactGenerator (I := Iᵦ) (orthogonalDoubledPlaneRotation (Q := Jᵦ) a)
        (orthogonalDoubledPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2)
    [Nontrivial (NormalizerMultiplicity Mᵦ (τ.ρ.comp (Nᵦ).subtype) trivB)] :
    let m := normalizerMultiplicityRepresentation Mᵦ (τ.ρ.comp (Nᵦ).subtype) trivB
    ∃ w : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup,
      (∀ i : b.support, w ((qB).symm (typeBStandardSimpleReflection n (s i))) =
        weylGroup.ofIdx P i) ∧ Representation.IsIrreducible m ∧
      IsPetiteWeylRepresentation P b (m.comp w.symm.toMonoidHom) := by
  intro m
  obtain ⟨q, hq, hsubset, hrow⟩ :=
    exists_typeB_weylEquiv_signedSubset_and_twoRow_petite P b s hC
  let w : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup := (qB).trans q
  let t := w.symm.toMonoidHom
  have ht : (qB).toMonoidHom.comp t = q.symm.toMonoidHom :=
    MonoidHom.ext (fun g ↦ (qB).apply_symm_apply (q.symm g))
  obtain ⟨hI, hc⟩ := typeB_sphericalMultiplicity_classEquiv_of_referenceRotationBounds τ hτ e a f hl hs
  refine ⟨w, fun i ↦ ?_, hI, ?_⟩
  · change q (qB ((qB).symm (typeBStandardSimpleReflection n (s i)))) = _
    rw [(qB).apply_symm_apply]
    exact hq i
  · change IsPetiteWeylRepresentation P b (m.comp t)
    rcases hc with h | ⟨k, _, ⟨E⟩⟩ | ⟨k, _, ⟨E⟩⟩
    · rw [show m = 1 from h]
      exact petiteWeyl_trivial_pullback P b t
    · apply petiteWeyl_of_equiv_pullback P b E t
      simpa only [MonoidHom.comp_assoc, ht] using hrow k
    · apply petiteWeyl_of_equiv_pullback P b E t
      simpa only [MonoidHom.comp_assoc, ht] using hsubset k

end TypeB

section TypeD

variable {n : ℕ}
local notation "Jᵈ" => Fin (n + 2)
local notation "𝔬₁" => 𝔬[Jᵈ]
local notation "Kᵈ" => SO[Jᵈ] × SO[Jᵈ]
local notation "Iᵈ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬₁) 𝓘(ℝ, ↥𝔬₁)
local notation "Nᵈ" => orthogonalProductSplitNormalizer (Function.Embedding.refl Jᵈ)
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := Jᵈ)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := Jᵈ))
local notation "trivD" => Representation.trivial ℂ (Nᵈ : Type _) ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- With the reference rotation bounds in the standard type D product,
the nonzero full spherical multiplicity is irreducible and petite for
the based identification of the compact and root Weyl groups.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeD_compactSpherical_irreducible_and_weylPetite
    (hn : 4 ≤ n + 2) (s : b.support ≃ Jᵈ)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j))
    (τ : FDRep ℂ Kᵈ) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ)
    (e : Fin 2 ⊕ U ≃ Jᵈ) (f : Fin 2 ⊕ V ≃ Jᵈ)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (rootCompactGenerator (I := Iᵈ) (orthogonalPairedPlaneRotation e f d)
          (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2)
    [Nontrivial (NormalizerMultiplicity Mᵈ (τ.ρ.comp (Nᵈ).subtype) trivD)] :
    let m := normalizerMultiplicityRepresentation Mᵈ (τ.ρ.comp (Nᵈ).subtype) trivD
    ∃ w : ↥Nᵈ ⧸ Mᵈ ≃* P.weylGroup,
      (∀ i : b.support, w ((qD).symm (typeDStandardSimpleReflection n (s i))) =
        weylGroup.ofIdx P i) ∧ Representation.IsIrreducible m ∧
      IsPetiteWeylRepresentation P b (m.comp w.symm.toMonoidHom) := by
  intro m
  obtain ⟨q, hq, hsubset, hmiddle, hrow⟩ :=
    exists_typeD_weylEquiv_signedSubset_and_twoRow_petite P b hn s hC
  let w : ↥Nᵈ ⧸ Mᵈ ≃* P.weylGroup := (qD).trans q
  let t := w.symm.toMonoidHom
  have ht : (qD).toMonoidHom.comp t = q.symm.toMonoidHom :=
    MonoidHom.ext (fun g ↦ (qD).apply_symm_apply (q.symm g))
  obtain ⟨hI, hc⟩ := typeD_sphericalMultiplicity_classEquiv_of_referenceRotationBounds τ hτ e f hl
  refine ⟨w, fun i ↦ ?_, hI, ?_⟩
  · change q (qD ((qD).symm (typeDStandardSimpleReflection n (s i)))) = _
    rw [(qD).apply_symm_apply]
    exact hq i
  · change IsPetiteWeylRepresentation P b (m.comp t)
    rcases hc with h | ⟨k, _, ⟨E⟩⟩ | ⟨k, _, ⟨E⟩⟩ | ⟨k, hk, a, _, ⟨E⟩⟩
    · rw [show m = 1 from h]
      exact petiteWeyl_trivial_pullback P b t
    · apply petiteWeyl_of_equiv_pullback P b E t
      simpa only [MonoidHom.comp_assoc, ht] using hrow k
    · apply petiteWeyl_of_equiv_pullback P b E t
      simpa only [MonoidHom.comp_assoc, ht] using hsubset k
    · apply petiteWeyl_of_equiv_pullback P b E t
      simpa only [MonoidHom.comp_assoc, ht] using hmiddle k hk a

end TypeD

end Langlands.RealCoveringGroups
