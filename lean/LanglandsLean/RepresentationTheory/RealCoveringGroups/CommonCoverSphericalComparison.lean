import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSurjectiveRealUnitarity

/-!
# Spherical complementary series through the same common-cover family

Both original base families are compared with one and the same original
family above. Each family retains its own compact group, real Lie algebra,
joint action algebra and original simple quotients. The parameter map is
the dual of the actual composite Cartan coordinate equivalence.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The original spherical complementary-series sets agree when the two
original families have the same common-cover family under the actual
surjective compact maps and complexified real Lie equivalences.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem distinguishedComplementarySeries_preimage_eq_of_common_surjective_comparison
    {A₀ A₁ A₂ K₀ K₁ K₂ L₀ L₁ L₂ : Type*}
    [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁]
    [AddCommGroup A₂] [Module ℝ A₂] [Group K₀] [Group K₁] [Group K₂]
    [LieRing L₀] [LieAlgebra ℝ L₀] [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂]
    {W₀ : (A₀ →ₗ[ℝ] ℂ) → Type*} {W₁ : (A₁ →ₗ[ℝ] ℂ) → Type*}
    {W₂ : (A₂ →ₗ[ℝ] ℂ) → Type*}
    [∀ ν, AddCommGroup (W₀ ν)] [∀ ν, Module ℂ (W₀ ν)]
    [∀ ν, AddCommGroup (W₁ ν)] [∀ ν, Module ℂ (W₁ ν)]
    [∀ ν, AddCommGroup (W₂ ν)] [∀ ν, Module ℂ (W₂ ν)]
    (ρ₀ : ∀ ν, Representation ℂ K₀ (W₀ ν))
    (d₀ : ∀ ν, (ℂ ⊗[ℝ] L₀) →ₗ⁅ℂ⁆ Module.End ℂ (W₀ ν))
    (ρ₁ : ∀ ν, Representation ℂ K₁ (W₁ ν))
    (d₁ : ∀ ν, (ℂ ⊗[ℝ] L₁) →ₗ⁅ℂ⁆ Module.End ℂ (W₁ ν))
    (ρ₂ : ∀ ν, Representation ℂ K₂ (W₂ ν))
    (d₂ : ∀ ν, (ℂ ⊗[ℝ] L₂) →ₗ⁅ℂ⁆ Module.End ℂ (W₂ ν))
    (a₁ : A₀ ≃ₗ[ℝ] A₁) (a₂ : A₀ ≃ₗ[ℝ] A₂)
    (q₁ : K₀ →* K₁) (hq₁ : Function.Surjective q₁)
    (q₂ : K₀ →* K₂) (hq₂ : Function.Surjective q₂)
    (r₁ : L₀ ≃ₗ⁅ℝ⁆ L₁) (r₂ : L₀ ≃ₗ⁅ℝ⁆ L₂)
    (c₁ : (ℂ ⊗[ℝ] L₀) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₁))
    (c₂ : (ℂ ⊗[ℝ] L₀) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂))
    (hc₁ : ∀ z X, c₁ (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r₁ X)
    (hc₂ : ∀ z X, c₂ (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r₂ X)
    (e₁ : ∀ ν, Representation.Equiv (ρ₀ (ν.comp a₁.toLinearMap)) ((ρ₁ ν).comp q₁))
    (e₂ : ∀ ν, Representation.Equiv (ρ₀ (ν.comp a₂.toLinearMap)) ((ρ₂ ν).comp q₂))
    (he₁ : ∀ ν X v, e₁ ν (d₀ (ν.comp a₁.toLinearMap) X v) =
      d₁ ν (c₁ X) (e₁ ν v))
    (he₂ : ∀ ν X v, e₂ ν (d₀ (ν.comp a₂.toLinearMap) X v) =
      d₂ ν (c₂ X) (e₂ ν v))
    (hD₁ : ∀ ν, HasDistinguishedJointTypeSubquotient
      (Representation.trivial ℂ K₁ ℂ) (ρ₁ ν) (d₁ ν))
    (hD₂ : ∀ ν, HasDistinguishedJointTypeSubquotient
      (Representation.trivial ℂ K₂ ℂ) (ρ₂ ν) (d₂ ν)) :
    distinguishedComplementarySeries (Representation.trivial ℂ K₁ ℂ) ρ₁ d₁ =
      (fun ν : A₁ →ₗ[ℝ] ℂ ↦ ν.comp (a₂.symm.trans a₁).toLinearMap) ⁻¹'
        distinguishedComplementarySeries (Representation.trivial ℂ K₂ ℂ) ρ₂ d₂ := by
  ext ν
  let η := ν.comp (a₂.symm.trans a₁).toLinearMap
  have hparam : η.comp a₂.toLinearMap = ν.comp a₁.toLinearMap := by
    ext X
    exact congrArg (fun Y ↦ ν (a₁ Y)) (a₂.symm_apply_apply X)
  have hU₁ :=
    isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
      (ρ₀ (ν.comp a₁.toLinearMap)) (d₀ (ν.comp a₁.toLinearMap))
      (ρ₁ ν) (d₁ ν) q₁ hq₁ r₁ c₁ hc₁ (e₁ ν) (he₁ ν) (hD₁ ν)
  have hU₂ :=
    isUnitarizableDistinguishedConstituent_iff_of_surjective_real_intertwining_equiv
      (ρ₀ (η.comp a₂.toLinearMap)) (d₀ (η.comp a₂.toLinearMap))
      (ρ₂ η) (d₂ η) q₂ hq₂ r₂ c₂ hc₂ (e₂ η) (he₂ η) (hD₂ η)
  rw [hparam] at hU₂
  exact hU₁.symm.trans hU₂

end Langlands.RealCoveringGroups
