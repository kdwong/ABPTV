import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactUnitarityDetection

/-!
# Unitarizability from petite positivity and detection

Home entry: `unitary_shimura.real_classical_injection`.
The normalized-form existence comparison of Theorem 13.10 and the
positivity equivalence of Proposition 13.21 are explicit hypotheses.
The latter is applied to normalized forms on the specified representations.
No proof of either prerequisite is assumed to have been verified here.
The positivity of a form supplied by unitarizability is proved directly.
-/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section PositiveForms

variable {K L U V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A positive definite invariant Hermitian form is normalized at every
specified compact type. -/
theorem isNormalizedHermitianForm_of_positive
    (μ : Representation ℂ K U) (π : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : IsInvariantHermitianForm π σ b)
    (hpos : ∀ v : V, v ≠ 0 → 0 < (b v v).re) :
    IsNormalizedHermitianForm μ π σ b := by
  refine ⟨hb, ⟨?_, ?_⟩, fun v _ hv ↦ hpos v hv⟩
  · intro v hv
    by_contra hne
    have hp := hpos v hne
    rw [hv v] at hp
    exact (lt_irrefl 0) hp
  · intro v hv
    by_contra hne
    have hp := hpos v hne
    rw [hv v] at hp
    exact (lt_irrefl 0) hp

/-- Unitarizability supplies a normalized invariant form that is nonnegative
on every compact family, independently of a long-intertwiner description. -/
theorem IsUnitarizable.exists_normalized_nonnegative_form
    {π : Representation ℂ K V} {σ : L →ₗ⁅ℝ⁆ Module.End ℂ V}
    (hU : IsUnitarizable π σ) (μ : Representation ℂ K U)
    (C : Set (FDRep ℂ K)) :
    ∃ b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      IsNormalizedHermitianForm μ π σ b ∧ IsNonnegativeOnCompactFamily C π b := by
  obtain ⟨b, hb, hpos⟩ := (isUnitarizable_iff π σ).mp hU
  refine ⟨b, isNormalizedHermitianForm_of_positive μ π σ b hb hpos, ?_⟩
  intro τ hτ v hv
  by_cases hz : v = 0
  · simp [hz]
  · exact (hpos v hz).le

end PositiveForms

/-- The pointwise implication in Corollary 13.22. The normalized-Hermitian
existence comparison is the required part of Theorem 13.10, and `h13_21`
is Proposition 13.21 for the specified compact families and parameter.
The detecting family may be on either side of the correspondence.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem unitarizable_of_petite_positivity_transfer
    {K K' L L' U U' V V' : Type*} [Group K] [Group K']
    [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
    (μ : Representation ℂ K U) (μ' : Representation ℂ K' U')
    (π : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (π' : Representation ℂ K' V') (σ' : L' →ₗ⁅ℝ⁆ Module.End ℂ V')
    (C : Set (FDRep ℂ K)) (C' : Set (FDRep ℂ K'))
    (h13_10 : (∃ b, IsNormalizedHermitianForm μ π σ b) →
      ∃ b', IsNormalizedHermitianForm μ' π' σ' b')
    (h13_21 : ∀ b b', IsNormalizedHermitianForm μ π σ b →
      IsNormalizedHermitianForm μ' π' σ' b' →
      (IsNonnegativeOnCompactFamily C π b ↔ IsNonnegativeOnCompactFamily C' π' b'))
    (hdetect : ∀ b', IsNormalizedHermitianForm μ' π' σ' b' →
      (IsUnitarizable π' σ' ↔ IsNonnegativeOnCompactFamily C' π' b'))
    (hU : IsUnitarizable π σ) : IsUnitarizable π' σ' := by
  obtain ⟨b, hb, hnonneg⟩ := hU.exists_normalized_nonnegative_form μ C
  obtain ⟨b', hb'⟩ := h13_10 ⟨b, hb⟩
  exact (hdetect b' hb').mpr ((h13_21 b b' hb hb').mp hnonneg)

/-- Precomposition with the specified real Cartan isomorphism is injective
on complex-valued real-linear parameters.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem parameterComparison_injective
    {A A' : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup A'] [Module ℝ A'] (D : A' ≃ₗ[ℝ] A) :
    Function.Injective (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) := by
  intro ν η he
  ext x
  obtain ⟨y, rfl⟩ := D.surjective x
  exact LinearMap.congr_fun he y

/-- The parameter comparison identifies exactly the two real parameter
domains; a parameter is real when all its values have zero imaginary part.

Blueprint: unitary_shimura.real_classical_injection
-/
theorem parameterComparison_image_real
    {A A' : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup A'] [Module ℝ A'] (D : A' ≃ₗ[ℝ] A) :
    (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap) '' {ν | ∀ x, (ν x).im = 0} =
      {η : A' →ₗ[ℝ] ℂ | ∀ x, (η x).im = 0} := by
  ext η
  constructor
  · rintro ⟨ν, hν, rfl⟩ x
    exact hν (D x)
  · intro hη
    refine ⟨η.comp D.symm.toLinearMap, fun x ↦ hη (D.symm x), ?_⟩
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.symm_apply_apply]

end Langlands.RealCoveringGroups
