import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDensity
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveBump
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regular averages approximate evaluation uniformly in a seminorm -/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {L : Type*} [TopologicalSpace L] [CompactSpace L] [T2Space L]
  [MeasurableSpace L] [BorelSpace L] (μ : Measure L)

  [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {R V : Type*} [CommRing R] [Algebra ℂ R]

/-- The approximation is simultaneous for all members of the family.

Blueprint: harish_chandra.compact_approximation
-/
theorem compact_approximation (r : R →ₐ[ℂ] C(L,ℂ))
    (hc : ∀ f, ∃ g, r g = star (r f))
    (hs : ∀ a b : L, a ≠ b → ∃ f, r f a ≠ r f b)
    (e : L) (F : V → C(L,ℂ)) (P : V → ℝ)
    (hp : ∀ v k, ‖F v k‖ ≤ P v)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in 𝓝 e, ∀ v, ‖F v e - F v k‖ ≤ δ * P v)
    (ε : ℝ) (he : 0 < ε) :
    ∃ f, ∀ v, ‖F v e - ∫ k, r f k * F v k ∂μ‖ ≤ ε * P v := by
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  obtain ⟨u,hu,hu',h₁⟩ := positive_bump μ (hl δ hd)
  let w : C(L,ℂ) := ⟨fun k ↦ (u k : ℂ),Complex.continuous_ofReal.comp u.continuous⟩
  obtain ⟨f,hf⟩ := compact_density r hc hs w hd
  refine ⟨f,fun v ↦ ?_⟩
  let g := fun k ↦ (u k + 1) * (δ * P v)
  have h₀ (k : L) : ‖(u k : ℂ) * F v e - r f k * F v k‖ ≤ g k := by
    have h : ‖(u k : ℂ) * (F v e - F v k)‖ ≤ u k * (δ * P v) := by
      by_cases h : ∀ v, ‖F v e - F v k‖ ≤ δ * P v
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hu k)]
        exact mul_le_mul_of_nonneg_left (h v) (hu k)
      · rw [hu' k h]
        simp
    have h' : ‖((u k : ℂ) - r f k) * F v k‖ ≤ δ * P v := by
      rw [norm_mul]
      exact mul_le_mul (hf k) (hp v k) (norm_nonneg _) hd.le
    rw [show (u k : ℂ)*F v e - r f k * F v k =
      (u k : ℂ)*(F v e - F v k) + ((u k : ℂ) - r f k)*F v k by ring]
    unfold g
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add h h')
  have hg : Integrable g μ := ((u.continuous.add continuous_const).mul continuous_const :
    Continuous g).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg' : (∫ k, g k ∂μ) = ε * P v := by
    unfold g
    rw [integral_mul_const,integral_add
      (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _),h₁,integral_const]
    simp [δ]
    ring
  have hb := norm_integral_le_of_norm_le hg (Eventually.of_forall h₀)
  have ha : Integrable (fun k ↦ (u k : ℂ) * F v e) μ :=
    (w.continuous.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb' : Integrable (fun k ↦ r f k * F v k) μ :=
    ((r f).continuous.mul (F v).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁' : (∫ k, (u k : ℂ) ∂μ) = Complex.ofReal (∫ k, u k ∂μ) :=
    integral_ofReal (𝕜 := ℂ) (f := u) (μ := μ)
  rw [integral_sub ha hb',integral_mul_const,h₁',h₁,Complex.ofReal_one,
    one_mul,hg'] at hb
  exact hb

end Langlands.HarishChandra.Jacquet
