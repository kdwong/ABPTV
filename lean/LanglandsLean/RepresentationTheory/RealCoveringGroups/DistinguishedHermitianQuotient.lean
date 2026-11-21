import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedPairedQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantSesquilinearHermitianization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientOrbit

/-! # Hermitian forms on distinguished quotients -/

noncomputable section

open Representation
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E L U W : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E K]
  [LieRing L] [LieAlgebra ℝ L]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]

local instance jointSubmoduleAddCommGroup {W g : Type*}
    [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
    {ρ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    (S : Submodule (jointActionAlgebra ρ d) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := W) S

local instance hermitianQuotientModuleReal (W : Type*)
    [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

local instance hermitianQuotientScalarTower (W : Type*)
    [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- A compact-invariant inner product satisfying the mixed Lie algebra
identity gives a nonzero invariant Hermitian form on the distinguished
quotient when the two distinguished quotients are isomorphic for both
actions.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem exists_distinguished_hermitianForm_of_mixed_inner
    (ρ : Representation ℂ K W) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := 𝓘(ℝ, E)) ρ)
    (d₁ d₂ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (hK : ∀ k v w, inner ℂ (ρ k v) (ρ k w) = inner ℂ v w)
    (hL : ∀ (X : L) (v w : W),
      inner ℂ (d₁ (1 ⊗ₜ[ℝ] X) v) w + inner ℂ v (d₂ (1 ⊗ₜ[ℝ] X) w) = 0)
    (hEq : JointCompactTypeSubquotientsEquivalent τ ρ d₁ ρ d₂) :
    ∃ (S : Submodule (jointActionAlgebra ρ d₁) W)
      (N : Submodule (jointActionAlgebra ρ d₁) S),
      IsSimpleModule (jointActionAlgebra ρ d₁) (S ⧸ N) ∧
      Module.finrank ℂ
        (τ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ d₁) (S ⧸ N))) = 1 ∧
      ∃ H : (S ⧸ N) →ₗ⋆[ℂ] (S ⧸ N) →ₗ[ℂ] ℂ, H ≠ 0 ∧
        IsInvariantHermitianForm (algebraActionRepresentation (jointActionCompactHom ρ d₁) (S ⧸ N))
          (realLieAction (jointActionLieRepresentation ρ d₁ (S ⧸ N))) H := by
  let M := τ.IntertwiningMap ρ
  have hpos : 0 < Module.finrank ℂ M := hm.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ M := Module.finite_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let A₁ := jointActionAlgebra ρ d₁
  let A₂ := jointActionAlgebra ρ d₂
  let κ₁ := jointActionCompactHom ρ d₁
  let κ₂ := jointActionCompactHom ρ d₂
  let S₁ := Submodule.span A₁ (Set.range f)
  let S₂ := Submodule.span A₂ (Set.range f)
  obtain ⟨N₁, hs₁, hm₁, _, _⟩ := exists_distinguished_type_subquotient κ₁ hτ hρ f hf hm
  obtain ⟨N₂, hs₂, hm₂, _, _⟩ := exists_distinguished_type_subquotient κ₂ hτ hρ f hf hm
  let Q₁ := S₁ ⧸ N₁
  let Q₂ := S₂ ⧸ N₂
  let ρ₁ := algebraActionRepresentation κ₁ Q₁
  let ρ₂ := algebraActionRepresentation κ₂ Q₂
  have hn₁ := (isSimpleModule_iff_isCoatom.mp hs₁).ne_top
  have hn₂ := (isSimpleModule_iff_isCoatom.mp hs₂).ne_top
  have hp₁ : 0 < Module.finrank ℂ (τ.IntertwiningMap ρ₁) := hm₁.symm ▸ Nat.zero_lt_one
  have hp₂ : 0 < Module.finrank ℂ (τ.IntertwiningMap ρ₂) := hm₂.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ (τ.IntertwiningMap ρ₁) := Module.finite_of_finrank_pos hp₁
  let : Module.Finite ℂ (τ.IntertwiningMap ρ₂) := Module.finite_of_finrank_pos hp₂
  obtain ⟨f₁, hf₁⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp₁
  obtain ⟨f₂, hf₂⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp₂
  obtain ⟨b, _, hb, hbK, hbL⟩ :=
    exists_invariant_pairing_of_cyclic_compact_type_quotients ρ τ d₁ d₂ f
      hρ.isLocallyFinite hf hm hK hL N₁ N₂ hn₁ hn₂
  obtain ⟨e, he⟩ := hEq S₁ N₁ S₂ N₂ hs₁ hs₂ f₁ f₂ hf₁ hf₂
  let : Module ℝ Q₁ := Module.restrictScalars ℝ ℂ Q₁
  let : Module ℝ Q₂ := Module.restrictScalars ℝ ℂ Q₂
  let : IsScalarTower ℝ ℂ Q₁ := IsScalarTower.restrictScalars ℝ ℂ Q₁
  let : IsScalarTower ℝ ℂ Q₂ := IsScalarTower.restrictScalars ℝ ℂ Q₂
  refine ⟨S₁, N₁, hs₁, hm₁, ?_⟩
  exact exists_nonzero_invariantHermitianForm_of_invariant_pairing_equiv ρ₁ ρ₂
    (realLieAction (jointActionLieRepresentation ρ d₁ Q₁))
    (realLieAction (jointActionLieRepresentation ρ d₂ Q₂))
    b hb hbK hbL e.toLinearEquiv (e.toIntertwiningMap.isIntertwining _ _)
    (fun X v ↦ he (1 ⊗ₜ[ℝ] X) v)

end Langlands.RealCoveringGroups
