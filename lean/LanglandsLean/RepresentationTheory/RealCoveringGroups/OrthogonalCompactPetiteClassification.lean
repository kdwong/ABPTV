import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylRealization

/-! # The spherical petite spectrum of the standard split orthogonal compact products -/

noncomputable section

open Matrix Representation RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {η : Type*} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local instance orthogonalPetiteSpectrumRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance orthogonalPetiteSpectrumScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "𝔬[" J "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
set_option quotPrecheck false in
local notation "Sph[" N "," M "," τ "]" =>
  normalizerMultiplicityRepresentation M ((τ).ρ.comp (N).subtype) (Representation.trivial ℂ N ℂ)
set_option quotPrecheck false in
local notation "Mult[" N "," M "," τ "]" =>
  NormalizerMultiplicity M ((τ).ρ.comp (N).subtype) (Representation.trivial ℂ N ℂ)

section General

variable {E H K : Type*} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K] [LieGroup I ∞ K]
  (Z : η → GroupLieAlgebra I K)

omit [LieGroup I ∞ K] in
private theorem referenceBound_of_family (τ : FDRep ℂ K)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
    (X : GroupLieAlgebra I K) (hX : ∃ i, Z i = X ∨ Z i = -X)
    (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ X).HasEigenvalue z) :
    ‖z‖ ≤ 2 := by
  obtain ⟨i, hi | hi⟩ := hX
  · exact hl.2 i z (hi.symm ▸ hz)
  · have hzi : (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
        (Z i)).HasEigenvalue (-z) := by
      rw [hi, imaginaryFiniteRepresentationDifferential_neg]
      apply Module.End.hasEigenvalue_neg_iff.mpr
      simpa only [neg_neg] using hz
    simpa only [norm_neg] using hl.2 i (-z) hzi

set_option backward.isDefEq.respectTransparency false in
omit [LieGroup I ∞ K] in
private theorem petite_iff_full_spherical_of_realization
    (L : Subgroup K) (C : Subgroup L) [C.Normal] (w : L ⧸ C ≃* P.weylGroup)
    (forward : ∀ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 →
      Nontrivial Mult[L,C,τ] →
      Representation.IsIrreducible Sph[L,C,τ] ∧
        IsPetiteWeylRepresentation P b ((Sph[L,C,τ]).comp w.symm.toMonoidHom))
    {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ P.weylGroup X)
    [Representation.IsIrreducible ρ]
    (reverse : IsPetiteWeylRepresentation P b ρ →
      ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
        Representation.IsIrreducible τ.ρ ∧
        HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
        ∃ j : IntertwiningMap (ρ.comp w.toMonoidHom) Sph[L,C,τ], Function.Injective j) :
    IsPetiteWeylRepresentation P b ρ ↔
      ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
        Representation.IsIrreducible τ.ρ ∧
        HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
        Nonempty (Representation.Equiv (ρ.comp w.toMonoidHom) Sph[L,C,τ]) := by
  let : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P.weylGroup) ρ.asModule
  constructor
  · intro hp
    obtain ⟨τ, hτ, hi, hl, j, hj⟩ := reverse hp
    let : Representation.IsIrreducible Sph[L,C,τ] := (forward τ hτ hi hl hj.nontrivial).1
    have hn : j ≠ 0 := by
      intro h
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      apply hx (hj ?_)
      simp [h]
    have hs := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hn
    exact ⟨τ, hτ, hi, hl, ⟨j.ofBijective ⟨hj, hs⟩⟩⟩
  · rintro ⟨τ, hτ, hi, hl, ⟨e⟩⟩
    have hp := (forward τ hτ hi hl e.injective.nontrivial).2
    have hpet := petiteWeyl_of_equiv_pullback P b e w.symm.toMonoidHom hp
    have hρ : (ρ.comp w.toMonoidHom).comp w.symm.toMonoidHom = ρ := by
      apply MonoidHom.ext
      intro g
      change ρ (w (w.symm g)) = ρ g
      rw [w.apply_symm_apply]
    rwa [hρ] at hpet

end General

section TypeB

variable {n : ℕ}
local notation "Jᵦ" => Fin (n + 1)
local notation "Aᵦ" => Unit ⊕ Jᵦ
local notation "Kᵦ" => SO[Aᵦ] × SO[Jᵦ]
set_option quotPrecheck false in
local notation "Iᵦ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[Aᵦ]) 𝓘(ℝ, ↥𝔬[Jᵦ])
set_option quotPrecheck false in
local notation "eB" => (⟨Sum.inr, Sum.inr_injective⟩ : Jᵦ ↪ Aᵦ)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- For standard type B generators containing the reference directions
up to sign, every full nonzero spherical multiplicity is irreducible and
petite. Every irreducible petite Weyl class is such a full multiplicity
for the same based Weyl isomorphism.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeB_compactSpherical_petite_iff_and_individual
    (s : b.support ≃ Jᵦ)
    (hC : ∀ u v, b.cartanMatrix u v = CartanMatrix.B (n + 1) (s u) (s v))
    (Z : η → GroupLieAlgebra Iᵦ Kᵦ)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (p a : Fin 2 ⊕ U ≃ Aᵦ) (r : Fin 2 ⊕ V ≃ Jᵦ)
    (hL : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∃ i, Z i = orthogonalPairedPlaneGenerator p r d ∨ Z i = -orthogonalPairedPlaneGenerator p r d)
    (hS : ∃ i, Z i = orthogonalDoubledPlaneGenerator a ∨
      Z i = -orthogonalDoubledPlaneGenerator a) :
    ∃ w : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup,
      (∀ i : b.support, w ((qB).symm (typeBStandardSimpleReflection n (s i))) =
        weylGroup.ofIdx P i) ∧
      (∀ (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ),
        Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 →
        Nontrivial Mult[Nᵦ,Mᵦ,τ] →
        Representation.IsIrreducible Sph[Nᵦ,Mᵦ,τ] ∧
        IsPetiteWeylRepresentation P b ((Sph[Nᵦ,Mᵦ,τ]).comp w.symm.toMonoidHom)) ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
        (ρ : Representation ℂ P.weylGroup X) [Representation.IsIrreducible ρ],
        IsPetiteWeylRepresentation P b ρ ↔
          ∃ (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ),
            Representation.IsIrreducible τ.ρ ∧
            HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
            Nonempty (Representation.Equiv (ρ.comp w.toMonoidHom) Sph[Nᵦ,Mᵦ,τ]) := by
  obtain ⟨q, hq, _⟩ := exists_typeB_weylEquiv_signedSubset_and_twoRow_petite P b s hC
  let w : ↥Nᵦ ⧸ Mᵦ ≃* P.weylGroup := (qB).trans q
  have hw (i : b.support) : w ((qB).symm (typeBStandardSimpleReflection n (s i))) =
      weylGroup.ofIdx P i := by
    change q (qB ((qB).symm (typeBStandardSimpleReflection n (s i)))) = _
    rw [(qB).apply_symm_apply]
    exact hq i
  have forward (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ)
      (hi : Representation.IsIrreducible τ.ρ)
      (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
      (hne : Nontrivial Mult[Nᵦ,Mᵦ,τ]) :
      Representation.IsIrreducible Sph[Nᵦ,Mᵦ,τ] ∧
      IsPetiteWeylRepresentation P b ((Sph[Nᵦ,Mᵦ,τ]).comp w.symm.toMonoidHom) := by
    let : Representation.IsIrreducible τ.ρ := hi
    let : Nontrivial Mult[Nᵦ,Mᵦ,τ] := hne
    obtain ⟨w', hw', hI, hpet⟩ := exists_typeB_compactSpherical_irreducible_and_weylPetite
      P b s hC τ hτ p a r (fun d hd ↦ referenceBound_of_family Z τ hτ hl _ (hL d hd))
      (referenceBound_of_family Z τ hτ hl _ hS)
    have he : w'.symm = w.symm := by
      apply weylMulEquiv_eq_of_simple_reflections P b
      intro i
      exact (w'.symm_apply_eq.mpr (hw' i).symm).trans (w.symm_apply_eq.mpr (hw i).symm).symm
    rw [he] at hpet
    exact ⟨hI, hpet⟩
  refine ⟨w, hw, forward, fun X _ _ ρ _ ↦ ?_⟩
  apply petite_iff_full_spherical_of_realization P b Z Nᵦ Mᵦ w forward ρ
  exact exists_typeBCompactWeylRealization P b s hC q hq Z hZ ρ

end TypeB

section TypeD

variable {n : ℕ}
local notation "Jᵈ" => Fin (n + 2)
local notation "Kᵈ" => SO[Jᵈ] × SO[Jᵈ]
set_option quotPrecheck false in
local notation "Iᵈ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[Jᵈ]) 𝓘(ℝ, ↥𝔬[Jᵈ])
local notation "Nᵈ" => orthogonalProductSplitNormalizer
  (Function.Embedding.refl Jᵈ)
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := Jᵈ)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := Jᵈ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- For standard type D generators containing the reference directions
up to sign, every full nonzero spherical multiplicity is irreducible and
petite. Every irreducible petite Weyl class is such a full multiplicity
for the same based Weyl isomorphism.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeD_compactSpherical_petite_iff_and_individual
    (hn : 4 ≤ n + 2) (s : b.support ≃ Jᵈ)
    (hC : ∀ u v, b.cartanMatrix u v = CartanMatrix.D (n + 2) (s u) (s v))
    (Z : η → GroupLieAlgebra Iᵈ Kᵈ)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (p : Fin 2 ⊕ U ≃ Jᵈ) (r : Fin 2 ⊕ V ≃ Jᵈ)
    (hL : ∀ d : ℝ, d = 1 ∨ d = -1 →
      ∃ i, Z i = orthogonalPairedPlaneGenerator p r d ∨ Z i = -orthogonalPairedPlaneGenerator p r d) :
    ∃ w : ↥Nᵈ ⧸ Mᵈ ≃* P.weylGroup,
      (∀ i : b.support, w ((qD).symm (typeDStandardSimpleReflection n (s i))) =
        weylGroup.ofIdx P i) ∧
      (∀ (τ : FDRep ℂ Kᵈ) (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ),
        Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 →
        Nontrivial Mult[Nᵈ,Mᵈ,τ] →
        Representation.IsIrreducible Sph[Nᵈ,Mᵈ,τ] ∧
        IsPetiteWeylRepresentation P b ((Sph[Nᵈ,Mᵈ,τ]).comp w.symm.toMonoidHom)) ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
        (ρ : Representation ℂ P.weylGroup X) [Representation.IsIrreducible ρ],
        IsPetiteWeylRepresentation P b ρ ↔
          ∃ (τ : FDRep ℂ Kᵈ) (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ),
            Representation.IsIrreducible τ.ρ ∧
            HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
            Nonempty (Representation.Equiv (ρ.comp w.toMonoidHom) Sph[Nᵈ,Mᵈ,τ]) := by
  obtain ⟨q, hq, _⟩ := exists_typeD_weylEquiv_signedSubset_and_twoRow_petite P b hn s hC
  let w : ↥Nᵈ ⧸ Mᵈ ≃* P.weylGroup := (qD).trans q
  have hw (i : b.support) : w ((qD).symm (typeDStandardSimpleReflection n (s i))) =
      weylGroup.ofIdx P i := by
    change q (qD ((qD).symm (typeDStandardSimpleReflection n (s i)))) = _
    rw [(qD).apply_symm_apply]
    exact hq i
  have forward (τ : FDRep ℂ Kᵈ) (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ)
      (hi : Representation.IsIrreducible τ.ρ)
      (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
      (hne : Nontrivial Mult[Nᵈ,Mᵈ,τ]) :
      Representation.IsIrreducible Sph[Nᵈ,Mᵈ,τ] ∧
      IsPetiteWeylRepresentation P b ((Sph[Nᵈ,Mᵈ,τ]).comp w.symm.toMonoidHom) := by
    let : Representation.IsIrreducible τ.ρ := hi
    let : Nontrivial Mult[Nᵈ,Mᵈ,τ] := hne
    obtain ⟨w', hw', hI, hpet⟩ := exists_typeD_compactSpherical_irreducible_and_weylPetite
      P b hn s hC τ hτ p r (fun d hd ↦ referenceBound_of_family Z τ hτ hl _ (hL d hd))
    have he : w'.symm = w.symm := by
      apply weylMulEquiv_eq_of_simple_reflections P b
      intro i
      exact (w'.symm_apply_eq.mpr (hw' i).symm).trans (w.symm_apply_eq.mpr (hw i).symm).symm
    rw [he] at hpet
    exact ⟨hI, hpet⟩
  refine ⟨w, hw, forward, fun X _ _ ρ _ ↦ ?_⟩
  apply petite_iff_full_spherical_of_realization P b Z Nᵈ Mᵈ w forward ρ
  exact exists_typeDCompactWeylRealization P b hn s hC q hq Z hZ ρ

end TypeD

end Langlands.RealCoveringGroups
