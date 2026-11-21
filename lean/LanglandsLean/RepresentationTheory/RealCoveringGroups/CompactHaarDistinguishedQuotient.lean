import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedHermitianQuotient

/-! # The distinguished quotients in a common compact realization -/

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

local instance haarJointSubmoduleAddCommGroup {W g : Type*}
    [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
    {ρ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    (S : Submodule (jointActionAlgebra ρ d) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := W) S

section

local instance compactHaarQuotientModuleReal (W : Type*)
    [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

local instance compactHaarQuotientScalarTower (W : Type*)
    [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- Existence of a distinguished subquotient carrying an invariant Hermitian form.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
def HasHermitianDistinguishedSubquotient
    (ρ : Representation ℂ K W) (τ : Representation ℂ K U)
    (d₁ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
    ∃ (S : Submodule (jointActionAlgebra ρ d₁) W)
      (N : Submodule (jointActionAlgebra ρ d₁) S),
      IsSimpleModule (jointActionAlgebra ρ d₁) (S ⧸ N) ∧
      Module.finrank ℂ
        (τ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ d₁) (S ⧸ N))) = 1 ∧
      ∃ H : (S ⧸ N) →ₗ⋆[ℂ] (S ⧸ N) →ₗ[ℂ] ℂ, H ≠ 0 ∧
        IsInvariantHermitianForm (algebraActionRepresentation (jointActionCompactHom ρ d₁) (S ⧸ N))
          (realLieAction (jointActionLieRepresentation ρ d₁ (S ⧸ N))) H

end

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The mixed Haar identity gives a nonzero invariant Hermitian form on the
distinguished quotient when the two distinguished quotients are isomorphic
as joint compact and Lie algebra representations.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_distinguished_hermitianForm_of_compact_haar
    (i : C →* K) (σ : Representation ℂ C V)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) (inferInstance : Module.Finite ℂ U) τ) :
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
  dsimp only
  intro d₁ d₂ hm hmix hEq
  let T := smoothLocallyFinitePart 𝓘(ℝ, E) (coind i σ)
  let ρ := T.toRepresentation
  have hρ := isSmoothLocallyFinite_smoothLocallyFinitePart (I := 𝓘(ℝ, E)) (coind i σ)
  obtain ⟨c, hc, hK⟩ := exists_compactInductionHaarPairing (IK := 𝓘(ℝ, E)) i σ μ
  let : InnerProductSpace.Core ℂ T.toSubmodule := c
  let : NormedAddCommGroup T.toSubmodule :=
    c.toNormedAddCommGroup
  let : InnerProductSpace ℂ T.toSubmodule := InnerProductSpace.ofCore c.toCore
  have hL (X : L) (v w : T.toSubmodule) :
      inner ℂ (d₁ (1 ⊗ₜ[ℝ] X) v) w + inner ℂ v (d₂ (1 ⊗ₜ[ℝ] X) w) = 0 := by
    change c.inner (d₁ (1 ⊗ₜ[ℝ] X) v) w + c.inner v (d₂ (1 ⊗ₜ[ℝ] X) w) = 0
    rw [hc, hc]
    exact hmix X v w
  exact exists_distinguished_hermitianForm_of_mixed_inner ρ τ hτ hρ d₁ d₂ hm hK hL hEq

end Langlands.RealCoveringGroups
