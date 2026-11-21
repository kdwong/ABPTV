import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarDistinguishedQuotient

/-! # Real scalar action in the compact Haar comparison -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C E L U V : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
  [Group C] [LieRing L] [LieAlgebra ℝ L]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The mixed Haar identity gives a nonzero invariant Hermitian form on the
distinguished quotient when the two distinguished quotients are isomorphic
as joint compact and Lie algebra representations.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_distinguished_hermitianForm_of_compact_haar_of_scalarTower
    (i : C →* K) (σ : Representation ℂ C V)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) (inferInstance : Module.Finite ℂ U) τ) :
    ∀ (m : Module ℝ (coindV i σ)) (hm : @IsScalarTower ℝ ℂ (coindV i σ) _ _ m.toSMul),
    let := m
    let := hm
    let T := smoothLocallyFinitePart 𝓘(ℝ, E) (coind i σ)
    let : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i σ) T.toSubmodule
    let ρ := T.toRepresentation
    ∀ (d₁ d₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule),
      Module.finrank ℂ (τ.IntertwiningMap ρ) = 1 →
      (∀ (X : L) (v w : T.toSubmodule),
        (∫ k, inner ℂ ((d₁ (1 ⊗ₜ[ℝ] X) v).val.val k) (w.val.val k) ∂μ) +
        (∫ k, inner ℂ (v.val.val k) ((d₂ (1 ⊗ₜ[ℝ] X) w).val.val k) ∂μ) = 0) →
      JointCompactTypeSubquotientsEquivalent τ ρ d₁ ρ d₂ →
      HasHermitianDistinguishedSubquotient ρ τ d₁ := by
  let m₀ : Module ℝ (coindV i σ) := inferInstance
  have hCanon : Module.restrictScalars ℝ ℂ (coindV i σ) = m₀ :=
    Module.ext' _ _ (fun r v ↦ algebraMap_smul ℂ r v)
  intro m hm
  have hM : m = m₀ := by
    let := m
    let := hm
    exact (Module.ext' (Module.restrictScalars ℝ ℂ (coindV i σ)) m
      (fun r v ↦ algebraMap_smul ℂ r v)).symm.trans hCanon
  cases hM
  exact exists_distinguished_hermitianForm_of_compact_haar (L := L) i σ μ τ hτ

end Langlands.RealCoveringGroups
