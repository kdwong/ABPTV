import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCompletedKernel
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive

/-! # Polynomial kernels in a minimal Jacquet module -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)
  {N : Set g} {a : g} (h : ∀ Y ∈ N, ∃ c : ℝ, 0 < c ∧ ⁅a,Y⁆ = (c : ℂ) • Y)

/-- Positive eigendirections in the Lie algebra give finite polynomial
kernels as soon as the first quotient is finite dimensional.

Blueprint: harish_chandra.positive_kernel
-/
theorem positive_kernel [Module.Finite ℂ (V ⧸ power (σ '' N) 1)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (aeval (completedGrading (positive_stable σ h)) p)) := by
  have hle : Submodule.span ℂ (σ '' N) ≤ LinearMap.range σ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,_,rfl⟩
    exact ⟨Y,rfl⟩
  have : Module.Finite ℂ (Submodule.span ℂ (σ '' N)) :=
    Submodule.finiteDimensional_of_le hle
  obtain ⟨S,ε,hε,hS,hN⟩ := positive_weights h
  refine finite_completed_kernel (positive_stable σ h) ?_ hε hS hp
  rintro _ ⟨Y,hy,rfl⟩
  obtain ⟨c,hc,he⟩ := hN _ hy
  have hf := σ.map_lie a Y
  rw [he,map_smul,Ring.lie_def] at hf
  exact ⟨c,hc,fun v ↦ LinearMap.congr_fun hf.symm v⟩

end Langlands.HarishChandra.Jacquet
