/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The pointwise tangent regularity lemmas from Mathlib revision 2cabef97b63d3275776b8b060d802de6a6fa1055. -/

public section
open Bundle Set Manifold
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I 1 M] [IsManifold I' 1 M']
  {m n : ℕ∞ω} {s : Set M} {f : M → M'}

theorem ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin
    {x₀ : TangentBundle I M} (hx₀ : x₀ ∈ TotalSpace.proj ⁻¹' s)
    (hf : CMDiffAt[s] n f x₀.1) (hmn : m + 1 ≤ n) (hs : UniqueMDiff[s]) :
    CMDiffAt[(π E (TangentSpace I) ⁻¹' s)] m (tangentMap[s] f) x₀ := by
  let s' : Set (TangentBundle I M) := (π E (TangentSpace I) ⁻¹' s)
  let b₁ : TangentBundle I M → M := fun p ↦ p.1
  let v : Π (y : TangentBundle I M), TangentSpace% (b₁ y) := fun y ↦ y.2
  have hv : CMDiffAt[s'] m (fun y ↦ (v y : TangentBundle I M)) x₀ := contMDiffWithinAt_id
  let b₂ : TangentBundle I M → M' := f ∘ b₁
  have hb₂ : CMDiffAt[s'] m b₂ x₀ :=
    (hf.of_le (le_self_add.trans hmn)).comp _
      (contMDiffWithinAt_proj (TangentSpace I)) (fun x h ↦ h)
  let ϕ : Π (y : TangentBundle I M), TangentSpace% (b₁ y) →L[𝕜] TangentSpace% (b₂ y) :=
    fun y ↦ mfderiv[s] f (b₁ y)
  have hϕ : CMDiffAt[s'] m (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E'
      (TangentSpace I' (M := M')) (b₁ x₀) (b₁ y) (b₂ x₀) (b₂ y) (ϕ y)) x₀ := by
    have A : CMDiffAt[s] m (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E'
        (TangentSpace I' (M := M')) (b₁ x₀) y (b₂ x₀) (f y) (mfderiv[s] f y)) (b₁ x₀) :=
      .mfderivWithin_const hf hmn hx₀ hs
    exact A.comp _ (contMDiffWithinAt_proj (TangentSpace I)) (fun x h ↦ h)
  exact ContMDiffWithinAt.clm_apply_of_inCoordinates hϕ hv hb₂


theorem ContMDiffAt.contMDiffAt_tangentMap
    {X : TangentBundle I M} (hf : CMDiffAt n f X.1) (hmn : m + 1 ≤ n) :
    CMDiffAt m (tangentMap% f) X := by
  rw [← contMDiffWithinAt_univ] at hf ⊢
  rw [← tangentMapWithin_univ]
  convert hf.contMDiffWithinAt_tangentMapWithin (by simp) hmn uniqueMDiffOn_univ
  simp


