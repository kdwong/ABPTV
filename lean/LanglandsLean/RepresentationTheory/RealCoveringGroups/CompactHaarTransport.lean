import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarQuotientScalarTower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedHermitianCommonRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCompactRealization

/-! # Transport of the mixed compact Haar pairing -/

noncomputable section

open Representation MeasureTheory
open scoped Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Compact multiplicity one and the mixed Haar identity give a Hermitian form on the
first distinguished subquotient when the two distinguished subquotients are isomorphic.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_distinguished_hermitianForm_of_mixed_haar_and_compact_equivs
    {K C E L U V W₁ W₂ : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [Group C] [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]
    (i : C →* K) (σ : Representation ℂ C V)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) (inferInstance : Module.Finite ℂ U) τ)
    (π₁ : Representation ℂ K W₁) (π₂ : Representation ℂ K W₂)
    (s₁ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (s₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W₂)
    (hEq : JointCompactTypeSubquotientsEquivalent τ π₁ s₁ π₂ s₂) :
    ∀ (m : Module ℝ (coindV i σ)) (hm : @IsScalarTower ℝ ℂ (coindV i σ) _ _ m.toSMul),
    let := m
    let := hm
    let T := smoothLocallyFinitePart 𝓘(ℝ, E) (coind i σ)
    let : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i σ) T.toSubmodule
    let ρ := T.toRepresentation
    ∀ (d₁ d₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule)
      (e₁ : Representation.Equiv ρ π₁) (e₂ : Representation.Equiv ρ π₂),
      (∀ X v, e₁ (d₁ X v) = s₁ X (e₁ v)) →
      (∀ X v, e₂ (d₂ X v) = s₂ X (e₂ v)) →
      Module.finrank ℂ (τ.IntertwiningMap ρ) = 1 →
      (∀ (X : L) (v w : T.toSubmodule),
        (∫ k, inner ℂ ((d₁ (1 ⊗ₜ[ℝ] X) v).val.val k) (w.val.val k) ∂μ) +
        (∫ k, inner ℂ (v.val.val k) ((d₂ (1 ⊗ₜ[ℝ] X) w).val.val k) ∂μ) = 0) →
      HasHermitianDistinguishedSubquotient π₁ τ s₁ := by
  intro m hm _ _ T _ ρ d₁ d₂ e₁ e₂ he₁ he₂ hmult hmix
  have hρ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) (V := T.toSubmodule) ρ :=
    isSmoothLocallyFinite_smoothLocallyFinitePart (I := 𝓘(ℝ, E)) (coind i σ)
  have h₁ := hasDistinguishedJointTypeSubquotient_of_compact_equiv (I := 𝓘(ℝ, E))
    (V := T.toSubmodule) s₁ e₁ hτ hρ hmult
  have h₂ := hasDistinguishedJointTypeSubquotient_of_compact_equiv (I := 𝓘(ℝ, E))
    (V := T.toSubmodule) s₂ e₂ hτ hρ hmult
  have hForm := exists_distinguished_hermitianForm_of_compact_haar_of_scalarTower (L := L)
    i σ μ τ hτ m hm d₁ d₂ hmult hmix
  exact exists_distinguished_hermitianForm_of_common_realization (L := L) τ ρ π₁ π₂
    d₁ d₂ s₁ s₂ e₁ e₂ he₁ he₂ h₁ h₂ hEq hForm

end Langlands.RealCoveringGroups
