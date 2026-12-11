import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneDoubleBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredHalfTurnAnticommutation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationPetiteNecessity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteForward
/-! # Two-row necessity for the actual right compact normalizer

Let $\mu_0$ be a genuine half-level representation of the actual right compact double cover. If
a genuine representation of level at most two restricts to the tensor of $\mu_0$ with an
irreducible representation of the normalizer quotient, the quotient factor is a two-row
representation of the coordinate permutation group. The tensor equivalence is used to transport
the given compact representation to its actual tensor space.

The final theorem applies this conclusion to a nonzero contravariant inducing occurrence. It
identifies both directions of the multiplicity space with the same two-row representation, using
self-duality. -/
noncomputable section
open LieAlgebra LieModule Matrix Module RealCoveringGroup Representation RootPairing
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
variable {n : ℕ} {R V F X : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [T2Space R] [AddCommGroup V]
  [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [AddCommGroup F]
  [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [AddCommGroup X]
  [Module ℂ X] [FiniteDimensional ℂ X]
local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ))
local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Dᵣ" => (typeBRightCompactNormalizerPermutation C).ker
local notation "wᵣ" => typeBRightCompactWeylEquiv C
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))] (E : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ :
  (Fin (n + 1)) ↦ (-1 : ℝ)))) (hz : (E C.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) = -1) (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
  (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))) (E r) :
  Module.End ℝ ((Fin (n + 1)) → ℝ)))
include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- An irreducible actual right-normalizer quotient factor of a genuine
compact tensor of level at most two is a two-row coordinate permutation
representation. The extending inducing representation has level one half. -/
theorem exists_typeBRightCompactTensor_twoRow_factor (hn : 1 ≤ n) [Nontrivial F]
    (ρ : Representation ℂ R V) (hgρ : C.IsGenuine ρ)
    (μ₀ : Representation ℂ R F) (hg₀ : C.IsGenuine μ₀)
    (σ : Representation ℂ (Nᵣ ⧸ Dᵣ) X) [IsIrreducible σ] :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ)
      (hμ₀ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ₀),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      Representation.Equiv (normalizerTensorRepresentation Dᵣ (μ₀.comp (Nᵣ).subtype) σ)
        (ρ.comp (Nᵣ).subtype) →
      ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ Nonempty (Representation.Equiv
        (σ.comp (wᵣ).symm.toMonoidHom) (typeATwoRowFDRep n k).ρ) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  intro hρ hμ₀ hlevel hhalf T; letI : Module ℝ (X ⊗[ℂ] F) := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ (X ⊗[ℂ] F) := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨ν, hν, ev, hνN⟩ := exists_smooth_compact_extension_of_normalizerEquiv
    (Nᵣ).subtype inferInstance (inferInstance : Module.Finite ℂ (X ⊗[ℂ] F))
    ρ hρ (normalizerTensorRepresentation Dᵣ (μ₀.comp (Nᵣ).subtype) σ) T
  let Z (e : U) := rootCompactGenerator (I := Iᵣ)
    (typeACoveredCompactPlaneRotation C hp e) (typeACoveredCompactPlaneRotation_zero C hp e)
  have hlevelν : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ν hν Z 2 :=
    (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hν hρ ev Z 2).mpr hlevel
  let τ := σ.comp (wᵣ).symm.toMonoidHom
  letI : IsIrreducible τ :=
    (irreducible_comp_surjective_iff _ (wᵣ).symm.surjective σ).mpr inferInstance
  let γ := typeACoveredCompactPlaneRotation C hp
  let B (g : U) := μ₀ (γ g Real.pi)
  let L := finiteRepresentationLieHom inferInstance ν hν
  have hgν : C.IsGenuine ν := by
    intro v; apply ev.injective
    exact (ev.toIntertwiningMap.isIntertwining _ _ C.z v).trans
      ((hgρ (ev v)).trans (ev.toLinearEquiv.map_neg v).symm)
  choose q hq hperm using fun g : U ↦ typeBRightCompactQuarter_rotation_data C hp g
  have hw (g : U) : wᵣ (QuotientGroup.mk (q g)) =
      Equiv.swap (g (.inl 0)) (g (.inl 1)) :=
    (typeBRightCompactWeylEquiv_mk C (q g)).trans (hperm g)
  have hσq (g : U) : σ (QuotientGroup.mk (q g)) =
      τ (Equiv.swap (g (.inl 0)) (g (.inl 1))) := by
    change σ _ = σ ((wᵣ).symm _); rw [← hw g, (wᵣ).symm_apply_apply]
  have hB (g : U) : B g * B g = -1 := by
    rw [← map_mul, ← typeACoveredCompactPlaneRotation_add C hp g, ← two_mul,
      typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx]
    exact LinearMap.ext hg₀
  have hL (g : U) : L (Z g) = (B g).lTensor X *
      ((τ (Equiv.swap (g (.inl 0)) (g (.inl 1)))).rTensor F - (1 / 2 : ℂ) • 1) := by
    have hs : (QuotientGroup.mk (q g) : Nᵣ ⧸ Dᵣ) ^ 2 = 1 := by
      apply (wᵣ).injective
      rw [map_pow, hw g, pow_two, Equiv.swap_mul_self, map_one]
    have h := petite_normalizerTensor_rotation_differential Dᵣ (Nᵣ).subtype σ
      inferInstance μ₀ hμ₀ inferInstance ν hν hνN (γ g)
      (contMDiff_typeACoveredCompactPlaneRotation C hp g)
      (typeACoveredCompactPlaneRotation_zero C hp g)
      (typeACoveredCompactPlaneRotation_add C hp g)
      (typeACoveredCompactPlaneRotation_four_pi C hp g) (hhalf.2 g) (hlevelν.2 g)
      (by rw [typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx];
          exact LinearMap.ext hgν) (hB g) (q g) (hq g) hs
    change finiteRepresentationDifferential inferInstance ν hν (Z g) = _
    simpa only [Z, B, γ, hσq] using h
  have hsign : ExcludesTripleSign τ := by
    intro a b c hab hac hbc v hv₁ hv₂
    obtain ⟨e, he₀, he₁⟩ := exists_typeA_planeIndexEquiv b a hab.symm
    obtain ⟨f, hf₀, hf₁⟩ := exists_typeA_planeIndexEquiv a c hac
    have hshare : e (.inl 1) = f (.inl 0) := he₁.trans hf₀.symm
    have hne : e (.inl 0) ≠ f (.inl 1) := by rw [he₀, hf₁]; exact hbc
    let Sop := τ (Equiv.swap (e (.inl 0)) (e (.inl 1)))
    let T := τ (Equiv.swap (f (.inl 0)) (f (.inl 1)))
    have hs : Sop * Sop = 1 := by rw [← map_mul, Equiv.swap_mul_self, map_one]
    have ht : T * T = 1 := by rw [← map_mul, Equiv.swap_mul_self, map_one]
    have hst : Sop * T * Sop = T * Sop * T := by
      change τ _ * τ _ * τ _ = τ _ * τ _ * τ _
      simp only [← map_mul]; congr 1
      rw [he₀, he₁, hf₀, hf₁]
      ext j
      by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hjc : j = c <;>
        simp_all [Equiv.swap_apply_def, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    have hdouble : ⁅L (Z e), ⁅L (Z e), L (Z f)⁆⁆ + L (Z f) = 0 := by
      rw [← L.map_lie, ← L.map_lie,
        typeBCoveredCompactPlaneRotation_doubleBracket C hp e f hshare hne,
        map_neg, neg_add_cancel]
    have hrel := petite_compact_rankTwo_tensor_relation_iff (B e) (B f) Sop T (hB e) (hB f)
      (genuine_typeBCoveredCompactPlaneRotation_pi_anticommute C hp E hz hx μ₀ hg₀
        e f hshare hne) hs ht hst
    have hrelation : ⁅(B e).lTensor X * (Sop.rTensor F - (1 / 2 : ℂ) • 1),
        ⁅(B e).lTensor X * (Sop.rTensor F - (1 / 2 : ℂ) • 1),
          (B f).lTensor X * (T.rTensor F - (1 / 2 : ℂ) • 1)⁆⁆ +
            (B f).lTensor X * (T.rTensor F - (1 / 2 : ℂ) • 1) = 0 := by
      rw [← hL e, ← hL f]; exact hdouble
    refine (hrel.mp hrelation) v ?_ ?_
    · simpa only [Sop, he₀, he₁, Equiv.swap_comm b a] using hv₁
    · simpa only [T, hf₀, hf₁] using hv₂
  rcases hsign.trivial_or_twoRow with htrivial | ⟨k, hk, htwoRow⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    change Nonempty (Representation.Equiv τ (Representation.trivial ℂ (Equiv.Perm J) ℂ))
    exact htrivial
  · refine ⟨k + 1, by simp only [Fintype.card_fin] at hk; omega, ?_⟩
    change Nonempty (Representation.Equiv τ (twoRowDeletionKernel (ι := J) k).toRepresentation)
    exact htwoRow
end Langlands.RealCoveringGroups
