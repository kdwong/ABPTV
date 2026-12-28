import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AnalyticCompactIntegral

/-! # Analytic scalar sections and their integrals -/

noncomputable section

open MeasureTheory Metric

namespace Langlands.RealCoveringGroups

variable {R V W : Type*} [TopologicalSpace R] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Local holomorphic extension in the split variable on discs
independent of the compact variable, with the prescribed derivative.

Blueprint: unitary_shimura.analytic_along
-/
def AnalyticAlong (D : Module.End ℂ V) (b : V → ℝ → R → ℂ) : Prop :=
  ∀ v (t : ℝ), ∃ (r : ℝ) (F G : ℂ → R → ℂ), 0 < r ∧
    (∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → F s = b v s ∧ G s = b (D v) s) ∧
    (∀ z ∈ ball (t : ℂ) r, Continuous (F z)) ∧
    ContinuousOn (Function.uncurry G) (closedBall (t : ℂ) r ×ˢ Set.univ) ∧
    ∀ z ∈ ball (t : ℂ) r, ∀ k, HasDerivAt (fun w ↦ F w k) (G z k) z

namespace AnalyticAlong

variable {D : Module.End ℂ V}

/-- Restriction at the centre of a disc is continuous in the compact variable.

Blueprint: unitary_shimura.analytic_along
-/
theorem continuous {b : V → ℝ → R → ℂ} (h : AnalyticAlong D b) (v : V) (t : ℝ) :
    Continuous (b v t) := by
  obtain ⟨_, F, _, hr, he, hc, _⟩ := h v t
  rw [← (he t (mem_ball_self hr)).1]
  exact hc _ (mem_ball_self hr)

variable [CompactSpace R] [MeasurableSpace R] [OpensMeasurableSpace R]

/-- The integral defines an analytic coefficient for the given initial pairing.

Blueprint: unitary_shimura.analytic_along
-/
theorem of_integral (dk : Measure R) [IsFiniteMeasure dk] (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (C : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → R → ℂ)
    (h : ∀ w, AnalyticAlong D (fun v ↦ C v w))
    (h₀ : ∀ v w, (∫ k, C v w 0 k ∂dk) = B v w) :
    ∃ m : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → ℂ, IsAnalyticCoefficient D B m ∧
      ∀ v w t, m v w t = ∫ k, C v w t k ∂dk := by
  have hi (v w t) : Integrable (C v w t) dk :=
    ((h w).continuous v t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let m : V →ₗ[ℂ] W →ₗ[ℂ] ℝ → ℂ := LinearMap.mk₂ ℂ (fun v w t ↦ ∫ k, C v w t k ∂dk)
    (fun v x w ↦ funext fun t ↦ by
      simp only [map_add, LinearMap.add_apply, Pi.add_apply]
      exact integral_add (hi _ _ _) (hi _ _ _))
    (fun c v w ↦ funext fun t ↦ by
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, integral_smul])
    (fun v w y ↦ funext fun t ↦ by
      simp only [map_add, Pi.add_apply]
      exact integral_add (hi _ _ _) (hi _ _ _))
    (fun c v w ↦ funext fun t ↦ by
      simp only [map_smul, Pi.smul_apply, integral_smul])
  have hm (v w t) := analytic_compact_integral dk (C v w) (C (D v) w) t (h w v t)
  exact ⟨m, ⟨fun v w t _ ↦ (hm v w t).1, h₀, fun v w t ↦ (hm v w t).2⟩, fun _ _ _ ↦ rfl⟩

end AnalyticAlong

end Langlands.RealCoveringGroups
