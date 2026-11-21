import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential

/-! # Spherical petite type B multiplicities for projected root curves -/

noncomputable section

open Matrix Representation RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {η : Type*} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {n : ℕ}

local instance typeBPetiteFromCurvesRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance typeBPetiteFromCurvesScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "𝔬[" J "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Jᵦ" => Fin (n + 1)
local notation "Aᵦ" => Unit ⊕ Jᵦ
local notation "Kᵦ" => SO[Aᵦ] × SO[Jᵦ]
set_option quotPrecheck false in
local notation "Iᵦ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[Aᵦ]) 𝓘(ℝ, ↥𝔬[Jᵦ])
set_option quotPrecheck false in
local notation "eB" => (Function.Embedding.inr : Jᵦ ↪ Aᵦ)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ))
set_option quotPrecheck false in
local notation "Sph[" τ "]" => normalizerMultiplicityRepresentation Mᵦ
  ((τ).ρ.comp (Nᵦ).subtype) (Representation.trivial ℂ Nᵦ ℂ)
set_option quotPrecheck false in
local notation "Mult[" τ "]" => NormalizerMultiplicity Mᵦ
  ((τ).ρ.comp (Nᵦ).subtype) (Representation.trivial ℂ Nᵦ ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The type B spherical petite classification for a projected family
of prescribed curves, with the Weyl identification in the specified
root coordinates.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem typeB_compactSpherical_petite_iff_and_individual_of_curves
    (e : Module.Basis Jᵦ ℝ M) (hroots : Set.range P.root = Langlands.RootData.rootSetB e)
    (s : b.support ≃ Jᵦ)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j))
    (hr : ∀ i : b.support, P.root i =
      if ((s i : Jᵦ) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i)) else e (s i))
    (c : η → ℝ → Kᵦ) (hc₀ : ∀ i, c i 0 = 1)
    (hc : ∀ i,
      (∃ (p : Fin 2 ⊕ U ≃ Aᵦ) (q : Fin 2 ⊕ V ≃ Jᵦ) (d : ℝ), (d = 1 ∨ d = -1) ∧
        ((∀ t, c i t = orthogonalPairedPlaneRotation p q d t) ∨
          ∀ t, c i t = orthogonalPairedPlaneRotation p q d (-t))) ∨
      ∃ p : Fin 2 ⊕ U ≃ Aᵦ, (∀ t, c i t = orthogonalDoubledPlaneRotation (Q := Jᵦ) p t) ∨
        ∀ t, c i t = orthogonalDoubledPlaneRotation (Q := Jᵦ) p (-t))
    (p a : Fin 2 ⊕ U ≃ Aᵦ) (q : Fin 2 ⊕ V ≃ Jᵦ)
    (hl : ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ i,
      (∀ t, c i t = orthogonalPairedPlaneRotation p q d t) ∨
        ∀ t, c i t = orthogonalPairedPlaneRotation p q d (-t))
    (hs : ∃ i, (∀ t, c i t = orthogonalDoubledPlaneRotation (Q := Jᵦ) a t) ∨
      ∀ t, c i t = orthogonalDoubledPlaneRotation (Q := Jᵦ) a (-t)) :
    let w := (qB).trans (signedPermutationWeylEquiv_of_rootSetB P e hroots)
    let Z := fun i ↦ rootCompactGenerator (I := Iᵦ) (c i) (hc₀ i)
    (∀ (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ → HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 →
      Nontrivial Mult[τ] → Representation.IsIrreducible Sph[τ] ∧
        IsPetiteWeylRepresentation P b ((Sph[τ]).comp w.symm.toMonoidHom)) ∧
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
      (ρ : Representation ℂ P.weylGroup X) [Representation.IsIrreducible ρ],
      IsPetiteWeylRepresentation P b ρ ↔
        ∃ (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ),
          Representation.IsIrreducible τ.ρ ∧
          HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
          Nonempty (Representation.Equiv (ρ.comp w.toMonoidHom) Sph[τ]) := by
  intro w Z
  have hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z :=
    isStandardOrthogonalGeneratorFamily_of_curves c hc₀ hc
  have hL (d : ℝ) (hd : d = 1 ∨ d = -1) :
      ∃ i, Z i = orthogonalPairedPlaneGenerator p q d ∨
        Z i = -orthogonalPairedPlaneGenerator p q d := by
    obtain ⟨i, hi⟩ := hl d hd
    exact ⟨i, rootCompactGenerator_eq_or_neg_of_eq_or_reverse (c i)
      (orthogonalPairedPlaneRotation p q d) (hc₀ i) (orthogonalPairedPlaneRotation_zero p q d)
      (contMDiff_orthogonalPairedPlaneRotation p q d) hi⟩
  have hS : ∃ i, Z i = orthogonalDoubledPlaneGenerator a ∨
      Z i = -orthogonalDoubledPlaneGenerator a := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, rootCompactGenerator_eq_or_neg_of_eq_or_reverse (c i)
      (orthogonalDoubledPlaneRotation a) (hc₀ i) (orthogonalDoubledPlaneRotation_zero a)
      (contMDiff_orthogonalDoubledPlaneRotation a) hi⟩
  obtain ⟨u, hu, hforward, hreverse⟩ :=
    exists_typeB_compactSpherical_petite_iff_and_individual P b s hC Z hZ p a q hL hS
  have hw (i : b.support) : w ((qB).symm (typeBStandardSimpleReflection n (s i))) =
      weylGroup.ofIdx P i := by
    change signedPermutationWeylEquiv_of_rootSetB P e hroots
      (qB ((qB).symm (typeBStandardSimpleReflection n (s i)))) = _
    rw [(qB).apply_symm_apply]
    exact signedPermutationWeylEquiv_of_rootSetB_simple P e hroots b s hr i
  have he : u.symm = w.symm := by
    apply weylMulEquiv_eq_of_simple_reflections P b
    intro i
    exact (u.symm_apply_eq.mpr (hu i).symm).trans (w.symm_apply_eq.mpr (hw i).symm).symm
  have h : u = w := congrArg MulEquiv.symm he
  rw [h] at hforward hreverse
  exact ⟨hforward, hreverse⟩

end Langlands.RealCoveringGroups
