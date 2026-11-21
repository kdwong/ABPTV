import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedHermitianComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointDistinguishedSubquotientEquivalence

/-! # Invariant forms on the original inducing realizations -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A mixed-form construction on a joint realization can be applied
after transporting the comparison and returned to the original subquotient.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_distinguished_hermitianForm_of_common_realization
    {K L U W W₁ W₂ : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (τ : Representation ℂ K U) (ρ : Representation ℂ K W)
    (π₁ : Representation ℂ K W₁) (π₂ : Representation ℂ K W₂)
    (d₁ d₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (s₁ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (s₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₂)
    (e₁ : Representation.Equiv ρ π₁) (e₂ : Representation.Equiv ρ π₂)
    (he₁ : ∀ X v, e₁ (d₁ X v) = s₁ X (e₁ v))
    (he₂ : ∀ X v, e₂ (d₂ X v) = s₂ X (e₂ v))
    (h₁ : HasDistinguishedJointTypeSubquotient τ π₁ s₁)
    (h₂ : HasDistinguishedJointTypeSubquotient τ π₂ s₂)
    (hEq : JointCompactTypeSubquotientsEquivalent τ π₁ s₁ π₂ s₂)
    (hForm : JointCompactTypeSubquotientsEquivalent τ ρ d₁ ρ d₂ →
      HasHermitianDistinguishedSubquotient ρ τ d₁) :
    HasHermitianDistinguishedSubquotient π₁ τ s₁ := by
  have hInv₁ (X : ℂ ⊗[ℝ] L) (v : W₁) : e₁.symm (s₁ X v) = d₁ X (e₁.symm v) := by
    apply e₁.injective
    change e₁ (e₁.symm (s₁ X v)) = e₁ (d₁ X (e₁.symm v))
    rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]
  have hInv₂ (X : ℂ ⊗[ℝ] L) (v : W₂) : e₂.symm (s₂ X v) = d₂ X (e₂.symm v) := by
    apply e₂.injective
    change e₂ (e₂.symm (s₂ X v)) = e₂ (d₂ X (e₂.symm v))
    rw [e₂.apply_symm_apply, he₂, e₂.apply_symm_apply]
  have hCommon : JointCompactTypeSubquotientsEquivalent τ ρ d₁ ρ d₂ :=
    JointCompactTypeSubquotientsEquivalent.of_intertwining_equivs
      (π₁ := ρ) (π₂ := ρ) (s₁ := d₁) (s₂ := d₂) hEq h₁ h₂ e₁.symm hInv₁ e₂.symm hInv₂
  have hH := hForm hCommon
  have hReturn : JointCompactTypeSubquotientsEquivalent τ ρ d₁ π₁ s₁ :=
    (jointCompactTypeSubquotientsEquivalent_of_intertwining_equiv τ π₁ s₁
    ρ d₁ e₁.symm hInv₁ h₁).symm
  exact HasHermitianDistinguishedSubquotient.of_comparison (L := L) hH hReturn h₁

end Langlands.RealCoveringGroups
