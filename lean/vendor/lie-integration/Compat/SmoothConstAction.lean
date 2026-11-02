/-
Copyright (c) 2026 Ben Eltschig. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Eltschig, Pepa Montero, Enrique Díaz Blanco
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Definitions and elementary instances from Mathlib revision 2cabef97b63d3275776b8b060d802de6a6fa1055, retained for the earlier pinned Mathlib. -/

public section
open scoped Manifold ContDiff

class ContMDiffConstVAdd {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (Γ : Type*) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [VAdd Γ M] : Prop where
  /-- For each `γ : Γ`, the map `fun x : M ↦ γ +ᵥ x` is Cⁿ. -/
  contMDiff_const_vadd : ∀ γ : Γ, CMDiff n fun x : M ↦ γ +ᵥ x

/-- Typeclass stating that for each `γ : Γ`, the scalar multiplication `fun x : M ↦ γ • x` is Cⁿ.
Unlike `ContMDiffSMul` (which requires the action to be Cⁿ jointly as a map `Γ × M → M`), no
topology or manifold structure on `Γ` is required, so this class also covers actions of discrete
groups by Cⁿ maps, e.g. the properly discontinuous actions used to construct quotient manifolds. -/
@[to_additive]
class ContMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (Γ : Type*) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [SMul Γ M] : Prop where
  /-- For each `γ : Γ`, the map `fun x : M ↦ γ • x` is Cⁿ. -/
  contMDiff_const_smul : ∀ γ : Γ, CMDiff n fun x : M ↦ γ • x


export ContMDiffConstVAdd (contMDiff_const_vadd)
export ContMDiffConstSMul (contMDiff_const_smul)

section ContMDiffConstSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {Γ : Type*} [SMul Γ M] {n : ℕ∞ω}

@[to_additive]
protected theorem ContMDiffConstSMul.of_le {m : ℕ∞ω} (h : n ≤ m)
    [ContMDiffConstSMul I m Γ M] : ContMDiffConstSMul I n Γ M  :=
  ⟨fun γ ↦ (contMDiff_const_smul γ).of_le h⟩

@[to_additive]
instance [ContMDiffConstSMul I ∞ Γ M] [ENat.LEInfty n] :
    ContMDiffConstSMul I n Γ M :=
  .of_le ENat.LEInfty.out

@[to_additive]
instance [ContMDiffConstSMul I ω Γ M] : ContMDiffConstSMul I n Γ M :=
  .of_le le_top

@[to_additive]
instance [ContinuousConstSMul Γ M] : ContMDiffConstSMul I 0 Γ M :=
  ⟨fun γ ↦ contMDiff_zero_iff.2 (continuous_const_smul γ)⟩

@[to_additive]
instance [ContMDiffConstSMul I 2 Γ M] : ContMDiffConstSMul I 1 Γ M :=
  .of_le one_le_two

/-- If an action is Cⁿ for some `n`, it is also continuous. This has to be a theorem instead of an
instance because `ContMDiffConstSMul` depends on parameters `I` and `n` that `ContinuousConstSMul`
doesn't. -/
@[to_additive]
lemma ContMDiffConstSMul.continuousConstSMul (n : ℕ∞ω) [ContMDiffConstSMul I n Γ M] :
    ContinuousConstSMul Γ M :=
  ⟨fun γ ↦ (contMDiff_const_smul (I := I) (n := n) γ).continuous⟩

end ContMDiffConstSMul

